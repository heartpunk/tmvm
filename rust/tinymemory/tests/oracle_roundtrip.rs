use hegel::generators as gs;
use hegel::TestCase;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};
use tinymemory::{dispatch, step, DispatchCase, HandlerKind, State, Status, StuckReason, RAM_SIZE};

struct Oracle {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}

impl Oracle {
    fn start() -> Self {
        let executable =
            std::env::var("TINYMORY_LEAN_ORACLE").expect("TINYMORY_LEAN_ORACLE must be set");
        let mut child = Command::new(executable)
            .arg("--oracle")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("Lean oracle must start");
        let input = child.stdin.take().expect("Lean oracle stdin must be piped");
        let output = BufReader::new(
            child
                .stdout
                .take()
                .expect("Lean oracle stdout must be piped"),
        );
        Self {
            child,
            input,
            output,
        }
    }

    fn ping(&mut self, request_id: u64, payload: u64) -> String {
        writeln!(self.input, "PING {request_id} {payload}").expect("request write must succeed");
        self.input.flush().expect("request flush must succeed");
        let mut response = String::new();
        self.output
            .read_line(&mut response)
            .expect("response read must succeed");
        response.trim_end().to_owned()
    }

    fn echo_state(&mut self, request_id: u64, state: &State) -> State {
        writeln!(self.input, "ECHO {request_id} {}", encode_state(state))
            .expect("state request write must succeed");
        self.input
            .flush()
            .expect("state request flush must succeed");
        let mut response = String::new();
        self.output
            .read_line(&mut response)
            .expect("state response read must succeed");
        let mut fields = response.split_whitespace();
        assert_eq!(
            fields.next(),
            Some("STATE"),
            "unexpected response: {response}"
        );
        assert_eq!(
            fields.next(),
            Some(request_id.to_string().as_str()),
            "mismatched request id"
        );
        decode_state(fields).expect("Lean state response must decode")
    }

    fn dispatch(&mut self, request_id: u64, state: &State) -> DispatchCase {
        writeln!(self.input, "DISPATCH {request_id} {}", encode_state(state))
            .expect("dispatch request write must succeed");
        self.input.flush().expect("dispatch flush must succeed");
        let mut response = String::new();
        self.output
            .read_line(&mut response)
            .expect("dispatch response read must succeed");
        let mut fields = response.split_whitespace();
        assert_eq!(
            fields.next(),
            Some("DISPATCH"),
            "unexpected response: {response}"
        );
        assert_eq!(
            fields.next(),
            Some(request_id.to_string().as_str()),
            "mismatched request id"
        );
        let code = parse_next(&mut fields, "dispatch code")
            .expect("Lean dispatch code must be an integer");
        assert!(fields.next().is_none(), "trailing dispatch fields");
        decode_dispatch(code).expect("Lean dispatch code must be recognized")
    }

    fn step(&mut self, request_id: u64, state: &State) -> Option<State> {
        writeln!(self.input, "STEP {request_id} {}", encode_state(state))
            .expect("step request write must succeed");
        self.input.flush().expect("step flush must succeed");
        let mut response = String::new();
        self.output
            .read_line(&mut response)
            .expect("step response read must succeed");
        let mut fields = response.split_whitespace();
        assert_eq!(
            fields.next(),
            Some("STEP"),
            "unexpected response: {response}"
        );
        assert_eq!(
            fields.next(),
            Some(request_id.to_string().as_str()),
            "mismatched request id"
        );
        match fields.next() {
            Some("NONE") => {
                assert!(fields.next().is_none(), "trailing terminal step fields");
                None
            }
            Some("SOME") => Some(decode_state(fields).expect("Lean successor must decode")),
            tag => panic!("unexpected step result tag {tag:?}"),
        }
    }

    fn shutdown(mut self) {
        writeln!(self.input, "QUIT").expect("quit write must succeed");
        self.input.flush().expect("quit flush must succeed");
        let mut response = String::new();
        self.output
            .read_line(&mut response)
            .expect("quit response read must succeed");
        assert_eq!(response.trim_end(), "BYE");
        assert!(self
            .child
            .wait()
            .expect("oracle wait must succeed")
            .success());
    }
}

static SHARED_ORACLE: OnceLock<Mutex<Oracle>> = OnceLock::new();
static NEXT_REQUEST_ID: AtomicU64 = AtomicU64::new(1000);

fn oracle_settings() -> hegel::Settings {
    let test_cases = std::env::var("TINYMORY_HEGEL_CASES")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(10);
    hegel::Settings::new().test_cases(test_cases)
}

fn shared_oracle() -> &'static Mutex<Oracle> {
    SHARED_ORACLE.get_or_init(|| Mutex::new(Oracle::start()))
}

fn status_code(status: Status) -> u8 {
    match status {
        Status::Running => 0,
        Status::Halted => 1,
        Status::Stuck(StuckReason::InvalidOpcode) => 2,
        Status::Stuck(StuckReason::InvalidRegister) => 3,
        Status::Stuck(StuckReason::MisalignedPc) => 4,
        Status::Stuck(StuckReason::MisalignedTarget) => 5,
        Status::Stuck(StuckReason::OutOfBounds) => 6,
    }
}

fn decode_dispatch(code: u8) -> Result<DispatchCase, String> {
    match code {
        0 => Ok(DispatchCase::Terminal),
        1 => Ok(DispatchCase::MisalignedPc),
        2 => Ok(DispatchCase::FetchOutOfBounds),
        3 => Ok(DispatchCase::InvalidOpcode),
        4 => Ok(DispatchCase::Halt),
        5 => Ok(DispatchCase::Handler(HandlerKind::Addi)),
        6 => Ok(DispatchCase::Handler(HandlerKind::Add)),
        7 => Ok(DispatchCase::Handler(HandlerKind::Lb)),
        8 => Ok(DispatchCase::Handler(HandlerKind::Sb)),
        9 => Ok(DispatchCase::Handler(HandlerKind::Beq)),
        10 => Ok(DispatchCase::Handler(HandlerKind::Goto)),
        11 => Ok(DispatchCase::Handler(HandlerKind::Slli)),
        12 => Ok(DispatchCase::Handler(HandlerKind::Srli)),
        13 => Ok(DispatchCase::Handler(HandlerKind::Srai)),
        14 => Ok(DispatchCase::Handler(HandlerKind::Mul)),
        _ => Err(format!("invalid dispatch code {code}")),
    }
}

fn decode_status(code: u8) -> Result<Status, String> {
    match code {
        0 => Ok(Status::Running),
        1 => Ok(Status::Halted),
        2 => Ok(Status::Stuck(StuckReason::InvalidOpcode)),
        3 => Ok(Status::Stuck(StuckReason::InvalidRegister)),
        4 => Ok(Status::Stuck(StuckReason::MisalignedPc)),
        5 => Ok(Status::Stuck(StuckReason::MisalignedTarget)),
        6 => Ok(Status::Stuck(StuckReason::OutOfBounds)),
        _ => Err(format!("invalid status code {code}")),
    }
}

fn encode_state(state: &State) -> String {
    let mut fields = Vec::with_capacity(2 + state.regs.len() + RAM_SIZE);
    fields.push(status_code(state.status).to_string());
    fields.push(state.pc.to_string());
    fields.extend(state.regs.iter().map(u32::to_string));
    fields.extend(state.mem.iter().map(u8::to_string));
    fields.join(" ")
}

fn decode_state<'a>(mut fields: impl Iterator<Item = &'a str>) -> Result<State, String> {
    let status = decode_status(parse_next(&mut fields, "status")?)?;
    let pc = parse_next(&mut fields, "pc")?;
    let mut state = State {
        status,
        pc,
        ..State::default()
    };
    for register in &mut state.regs {
        *register = parse_next(&mut fields, "register")?;
    }
    for byte in &mut state.mem {
        *byte = parse_next(&mut fields, "memory byte")?;
    }
    if fields.next().is_some() {
        return Err("trailing state fields".to_owned());
    }
    Ok(state)
}

fn parse_next<'a, T: std::str::FromStr>(
    fields: &mut impl Iterator<Item = &'a str>,
    name: &str,
) -> Result<T, String> {
    fields
        .next()
        .ok_or_else(|| format!("missing {name}"))?
        .parse()
        .map_err(|_| format!("invalid {name}"))
}

#[test]
fn one_oracle_process_serves_repeated_requests() {
    let mut oracle = Oracle::start();
    let process_id = oracle.child.id();
    assert_eq!(oracle.ping(1, 41), "PONG 1 41");
    assert_eq!(oracle.ping(2, 99), "PONG 2 99");
    assert_eq!(oracle.ping(3, 0), "PONG 3 0");
    assert_eq!(oracle.child.id(), process_id);
    oracle.shutdown();
}

#[test]
fn complete_observable_state_roundtrips_through_lean() {
    let mut state = State {
        status: Status::Stuck(StuckReason::MisalignedTarget),
        pc: 0xfedc_ba98,
        ..State::default()
    };
    state.regs[0] = 0xfeed_face;
    for (index, register) in state.regs[1..].iter_mut().enumerate() {
        *register = 0x1020_3040u32.wrapping_mul((index + 1) as u32);
    }
    for (index, byte) in state.mem.iter_mut().enumerate() {
        *byte = index.wrapping_mul(37).wrapping_add(11) as u8;
    }

    let mut oracle = Oracle::start();
    let observed = oracle.echo_state(7, &state);
    oracle.shutdown();

    assert_eq!(observed, state);
}

#[hegel::test(oracle_settings())]
fn generated_predispatch_matches_lean(tc: TestCase) {
    let route = tc.draw(gs::integers::<u8>().min_value(0).max_value(14));
    let seed = tc.draw(gs::integers::<u32>());
    let mut state = State::default();
    for (index, register) in state.regs[1..].iter_mut().enumerate() {
        *register = seed.rotate_left(index as u32);
    }
    for (index, byte) in state.mem.iter_mut().enumerate() {
        *byte = seed.wrapping_add(index as u32) as u8;
    }
    match route {
        0 => state.status = Status::Halted,
        1 => state.pc = 1,
        2 => state.pc = RAM_SIZE as u32,
        3 => state.mem[0] = u8::MAX,
        4 => state.mem[0] = 0,
        5..=14 => state.mem[0] = route - 4,
        _ => unreachable!("bounded generator produced an invalid route"),
    }

    let expected = dispatch(&state);
    let request_id = NEXT_REQUEST_ID.fetch_add(1, Ordering::Relaxed);
    let observed = shared_oracle()
        .lock()
        .expect("shared Lean oracle mutex must not be poisoned")
        .dispatch(request_id, &state);

    assert_eq!(observed, expected);
}

#[hegel::test(oracle_settings())]
fn generated_addi_slice_matches_complete_lean_successor(tc: TestCase) {
    let route = tc.draw(gs::integers::<u8>().min_value(0).max_value(8));
    let seed = tc.draw(gs::integers::<u32>());
    let rd = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let rs1 = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let immediate = tc.draw(gs::integers::<u8>());
    let mut state = State::default();
    for (index, register) in state.regs[1..].iter_mut().enumerate() {
        *register = seed.rotate_left(index as u32);
    }
    for (index, byte) in state.mem.iter_mut().enumerate() {
        *byte = seed.wrapping_add(index as u32) as u8;
    }
    match route {
        0 => state.status = Status::Halted,
        1 => state.pc = 1,
        2 => state.pc = RAM_SIZE as u32,
        3 => state.mem[0] = u8::MAX,
        4 => state.mem[0] = 0,
        5 => state.mem[..4].copy_from_slice(&[1, rd, rs1, immediate]),
        6 => state.mem[..4].copy_from_slice(&[1, 8, rs1, immediate]),
        7 => state.mem[..4].copy_from_slice(&[1, rd, 8, immediate]),
        8 => state.mem[..4].copy_from_slice(&[1, 0, 0, immediate]),
        _ => unreachable!("bounded generator produced an invalid route"),
    }

    let actual = step(&state);
    let request_id = NEXT_REQUEST_ID.fetch_add(1, Ordering::Relaxed);
    let expected = shared_oracle()
        .lock()
        .expect("shared Lean oracle mutex must not be poisoned")
        .step(request_id, &state);
    assert_eq!(actual, expected);
}

#[hegel::test(oracle_settings())]
fn generated_add_slice_matches_complete_lean_successor(tc: TestCase) {
    let route = tc.draw(gs::integers::<u8>().min_value(0).max_value(9));
    let seed = tc.draw(gs::integers::<u32>());
    let rd = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let rs1 = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let rs2 = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let mut state = State::default();
    for (index, register) in state.regs[1..].iter_mut().enumerate() {
        *register = seed.rotate_left(index as u32);
    }
    for (index, byte) in state.mem.iter_mut().enumerate() {
        *byte = seed.wrapping_add(index as u32) as u8;
    }
    match route {
        0 => state.status = Status::Halted,
        1 => state.pc = 1,
        2 => state.pc = RAM_SIZE as u32,
        3 => state.mem[0] = u8::MAX,
        4 => state.mem[0] = 0,
        5 => state.mem[..4].copy_from_slice(&[2, rd, rs1, rs2]),
        6 => state.mem[..4].copy_from_slice(&[2, 8, rs1, rs2]),
        7 => state.mem[..4].copy_from_slice(&[2, rd, 8, rs2]),
        8 => state.mem[..4].copy_from_slice(&[2, rd, rs1, 8]),
        9 => state.mem[..4].copy_from_slice(&[2, 0, 0, rs2]),
        _ => unreachable!("bounded generator produced an invalid route"),
    }

    let actual = step(&state);
    let request_id = NEXT_REQUEST_ID.fetch_add(1, Ordering::Relaxed);
    let expected = shared_oracle()
        .lock()
        .expect("shared Lean oracle mutex must not be poisoned")
        .step(request_id, &state);
    assert_eq!(actual, expected);
}

#[hegel::test(oracle_settings())]
fn generated_mul_slice_matches_complete_lean_successor(tc: TestCase) {
    let route = tc.draw(gs::integers::<u8>().min_value(0).max_value(9));
    let seed = tc.draw(gs::integers::<u32>());
    let rd = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let rs1 = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let rs2 = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let mut state = State::default();
    for (index, register) in state.regs[1..].iter_mut().enumerate() {
        *register = seed.rotate_left(index as u32);
    }
    for (index, byte) in state.mem.iter_mut().enumerate() {
        *byte = seed.wrapping_add(index as u32) as u8;
    }
    match route {
        0 => state.status = Status::Halted,
        1 => state.pc = 1,
        2 => state.pc = RAM_SIZE as u32,
        3 => state.mem[0] = u8::MAX,
        4 => state.mem[0] = 0,
        5 => state.mem[..4].copy_from_slice(&[10, rd, rs1, rs2]),
        6 => state.mem[..4].copy_from_slice(&[10, 8, rs1, rs2]),
        7 => state.mem[..4].copy_from_slice(&[10, rd, 8, rs2]),
        8 => state.mem[..4].copy_from_slice(&[10, rd, rs1, 8]),
        9 => state.mem[..4].copy_from_slice(&[10, 0, 0, rs2]),
        _ => unreachable!("bounded generator produced an invalid route"),
    }

    let actual = step(&state);
    let request_id = NEXT_REQUEST_ID.fetch_add(1, Ordering::Relaxed);
    let expected = shared_oracle()
        .lock()
        .expect("shared Lean oracle mutex must not be poisoned")
        .step(request_id, &state);
    assert_eq!(actual, expected);
}

#[hegel::test(oracle_settings())]
fn generated_slli_slice_matches_complete_lean_successor(tc: TestCase) {
    let route = tc.draw(gs::integers::<u8>().min_value(0).max_value(8));
    let seed = tc.draw(gs::integers::<u32>());
    let rd = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let rs1 = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let shift = tc.draw(gs::integers::<u8>());
    let mut state = State::default();
    for (index, register) in state.regs[1..].iter_mut().enumerate() {
        *register = seed.rotate_left(index as u32);
    }
    for (index, byte) in state.mem.iter_mut().enumerate() {
        *byte = seed.wrapping_add(index as u32) as u8;
    }
    match route {
        0 => state.status = Status::Halted,
        1 => state.pc = 1,
        2 => state.pc = RAM_SIZE as u32,
        3 => state.mem[0] = u8::MAX,
        4 => state.mem[0] = 0,
        5 => state.mem[..4].copy_from_slice(&[7, rd, rs1, shift]),
        6 => state.mem[..4].copy_from_slice(&[7, 8, rs1, shift]),
        7 => state.mem[..4].copy_from_slice(&[7, rd, 8, shift]),
        8 => state.mem[..4].copy_from_slice(&[7, 0, 0, shift]),
        _ => unreachable!("bounded generator produced an invalid route"),
    }

    let actual = step(&state);
    let request_id = NEXT_REQUEST_ID.fetch_add(1, Ordering::Relaxed);
    let expected = shared_oracle()
        .lock()
        .expect("shared Lean oracle mutex must not be poisoned")
        .step(request_id, &state);
    assert_eq!(actual, expected);
}

#[hegel::test(oracle_settings())]
fn generated_srli_slice_matches_complete_lean_successor(tc: TestCase) {
    let route = tc.draw(gs::integers::<u8>().min_value(0).max_value(8));
    let seed = tc.draw(gs::integers::<u32>());
    let rd = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let rs1 = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let shift = tc.draw(gs::integers::<u8>());
    let mut state = State::default();
    for (index, register) in state.regs[1..].iter_mut().enumerate() {
        *register = seed.rotate_left(index as u32);
    }
    for (index, byte) in state.mem.iter_mut().enumerate() {
        *byte = seed.wrapping_add(index as u32) as u8;
    }
    match route {
        0 => state.status = Status::Halted,
        1 => state.pc = 1,
        2 => state.pc = RAM_SIZE as u32,
        3 => state.mem[0] = u8::MAX,
        4 => state.mem[0] = 0,
        5 => state.mem[..4].copy_from_slice(&[8, rd, rs1, shift]),
        6 => state.mem[..4].copy_from_slice(&[8, 8, rs1, shift]),
        7 => state.mem[..4].copy_from_slice(&[8, rd, 8, shift]),
        8 => state.mem[..4].copy_from_slice(&[8, 0, 0, shift]),
        _ => unreachable!("bounded generator produced an invalid route"),
    }

    let actual = step(&state);
    let request_id = NEXT_REQUEST_ID.fetch_add(1, Ordering::Relaxed);
    let expected = shared_oracle()
        .lock()
        .expect("shared Lean oracle mutex must not be poisoned")
        .step(request_id, &state);
    assert_eq!(actual, expected);
}

#[hegel::test(oracle_settings())]
fn generated_srai_slice_matches_complete_lean_successor(tc: TestCase) {
    let route = tc.draw(gs::integers::<u8>().min_value(0).max_value(8));
    let seed = tc.draw(gs::integers::<u32>());
    let rd = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let rs1 = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let shift = tc.draw(gs::integers::<u8>());
    let mut state = State::default();
    for (index, register) in state.regs[1..].iter_mut().enumerate() {
        *register = seed.rotate_left(index as u32);
    }
    for (index, byte) in state.mem.iter_mut().enumerate() {
        *byte = seed.wrapping_add(index as u32) as u8;
    }
    match route {
        0 => state.status = Status::Halted,
        1 => state.pc = 1,
        2 => state.pc = RAM_SIZE as u32,
        3 => state.mem[0] = u8::MAX,
        4 => state.mem[0] = 0,
        5 => state.mem[..4].copy_from_slice(&[9, rd, rs1, shift]),
        6 => state.mem[..4].copy_from_slice(&[9, 8, rs1, shift]),
        7 => state.mem[..4].copy_from_slice(&[9, rd, 8, shift]),
        8 => state.mem[..4].copy_from_slice(&[9, 0, 0, shift]),
        _ => unreachable!("bounded generator produced an invalid route"),
    }

    let actual = step(&state);
    let request_id = NEXT_REQUEST_ID.fetch_add(1, Ordering::Relaxed);
    let expected = shared_oracle()
        .lock()
        .expect("shared Lean oracle mutex must not be poisoned")
        .step(request_id, &state);
    assert_eq!(actual, expected);
}

#[hegel::test(oracle_settings())]
fn generated_lb_slice_matches_complete_lean_successor(tc: TestCase) {
    let route = tc.draw(gs::integers::<u8>().min_value(0).max_value(11));
    let seed = tc.draw(gs::integers::<u32>());
    let rd = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let rs1 = tc.draw(gs::integers::<u8>().min_value(1).max_value(7));
    let address = tc.draw(
        gs::integers::<u16>()
            .min_value(0)
            .max_value((RAM_SIZE - 1) as u16),
    );
    let mut state = State::default();
    state.regs[0] = seed;
    for (index, register) in state.regs[1..].iter_mut().enumerate() {
        *register = seed.rotate_left(index as u32);
    }
    for (index, byte) in state.mem.iter_mut().enumerate() {
        *byte = seed.wrapping_add(index as u32) as u8;
    }
    match route {
        0 => state.status = Status::Halted,
        1 => state.pc = 1,
        2 => state.pc = RAM_SIZE as u32,
        3 => state.mem[0] = u8::MAX,
        4 => state.mem[0] = 0,
        5 => {
            state.regs[rs1 as usize] = u32::from(address);
            state.mem[..4].copy_from_slice(&[3, rd, rs1, 0]);
        }
        6 => {
            state.regs[rs1 as usize] = u32::from(address.max(1));
            state.mem[..4].copy_from_slice(&[3, rd, rs1, 0xff]);
        }
        7 => state.mem[..4].copy_from_slice(&[3, rd, 0, 0xff]),
        8 => {
            state.regs[rs1 as usize] = RAM_SIZE as u32;
            state.mem[..4].copy_from_slice(&[3, rd, rs1, 0]);
        }
        9 => state.mem[..4].copy_from_slice(&[3, 8, 0, 0xff]),
        10 => state.mem[..4].copy_from_slice(&[3, rd, 8, 0]),
        11 => state.mem[..4].copy_from_slice(&[3, 0, 0, 0]),
        _ => unreachable!("bounded generator produced an invalid route"),
    }

    let actual = step(&state);
    let request_id = NEXT_REQUEST_ID.fetch_add(1, Ordering::Relaxed);
    let expected = shared_oracle()
        .lock()
        .expect("shared Lean oracle mutex must not be poisoned")
        .step(request_id, &state);
    assert_eq!(actual, expected);
}

#[hegel::test(oracle_settings())]
fn generated_sb_slice_matches_complete_lean_successor(tc: TestCase) {
    let route = tc.draw(gs::integers::<u8>().min_value(0).max_value(11));
    let seed = tc.draw(gs::integers::<u32>());
    let rs2 = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let rs1 = tc.draw(gs::integers::<u8>().min_value(1).max_value(7));
    let address = tc.draw(
        gs::integers::<u16>()
            .min_value(0)
            .max_value((RAM_SIZE - 1) as u16),
    );
    let mut state = State::default();
    for (index, register) in state.regs[1..].iter_mut().enumerate() {
        *register = seed.rotate_left(index as u32);
    }
    for (index, byte) in state.mem.iter_mut().enumerate() {
        *byte = seed.wrapping_add(index as u32) as u8;
    }
    match route {
        0 => state.status = Status::Halted,
        1 => state.pc = 1,
        2 => state.pc = RAM_SIZE as u32,
        3 => state.mem[0] = u8::MAX,
        4 => state.mem[0] = 0,
        5 => {
            state.regs[rs1 as usize] = u32::from(address);
            state.mem[..4].copy_from_slice(&[4, rs2, rs1, 0]);
        }
        6 => {
            state.regs[rs1 as usize] = u32::from(address.max(1));
            state.mem[..4].copy_from_slice(&[4, rs2, rs1, 0xff]);
        }
        7 => state.mem[..4].copy_from_slice(&[4, rs2, 0, 0xff]),
        8 => {
            state.regs[rs1 as usize] = RAM_SIZE as u32;
            state.mem[..4].copy_from_slice(&[4, rs2, rs1, 0]);
        }
        9 => state.mem[..4].copy_from_slice(&[4, 8, 0, 0xff]),
        10 => state.mem[..4].copy_from_slice(&[4, rs2, 8, 0]),
        11 => state.mem[..4].copy_from_slice(&[4, 0, 0, 0]),
        _ => unreachable!("bounded generator produced an invalid route"),
    }

    let actual = step(&state);
    let request_id = NEXT_REQUEST_ID.fetch_add(1, Ordering::Relaxed);
    let expected = shared_oracle()
        .lock()
        .expect("shared Lean oracle mutex must not be poisoned")
        .step(request_id, &state);
    assert_eq!(actual, expected);
}

#[hegel::test(oracle_settings())]
fn generated_beq_slice_matches_complete_lean_successor(tc: TestCase) {
    let route = tc.draw(gs::integers::<u8>().min_value(0).max_value(12));
    let seed = tc.draw(gs::integers::<u32>());
    let mut state = State::default();
    for (index, register) in state.regs[1..].iter_mut().enumerate() {
        *register = seed.rotate_left(index as u32);
    }
    for (index, byte) in state.mem.iter_mut().enumerate() {
        *byte = seed.wrapping_add(index as u32) as u8;
    }
    match route {
        0 => state.status = Status::Halted,
        1 => state.pc = 1,
        2 => state.pc = RAM_SIZE as u32,
        3 => state.mem[0] = u8::MAX,
        4 => state.mem[0] = 0,
        5 => {
            state.regs[1] = seed;
            state.regs[2] = seed;
            state.mem[..4].copy_from_slice(&[5, 1, 2, 4]);
        }
        6 => {
            state.pc = 4;
            state.regs[1] = seed;
            state.regs[2] = seed;
            state.mem[4..8].copy_from_slice(&[5, 1, 2, 0xfc]);
        }
        7 => {
            state.regs[1] = seed;
            state.regs[2] = seed;
            state.mem[..4].copy_from_slice(&[5, 1, 2, 2]);
        }
        8 => {
            state.regs[1] = seed;
            state.regs[2] = seed.wrapping_add(1);
            state.mem[..4].copy_from_slice(&[5, 1, 2, 2]);
        }
        9 => state.mem[..4].copy_from_slice(&[5, 8, 0, 2]),
        10 => state.mem[..4].copy_from_slice(&[5, 0, 8, 2]),
        11 => {
            state.regs[1] = seed;
            state.regs[2] = seed;
            state.mem[..4].copy_from_slice(&[5, 1, 2, 0xfc]);
        }
        12 => state.mem[..4].copy_from_slice(&[5, 0, 0, 4]),
        _ => unreachable!("bounded generator produced an invalid route"),
    }

    let actual = step(&state);
    let request_id = NEXT_REQUEST_ID.fetch_add(1, Ordering::Relaxed);
    let expected = shared_oracle()
        .lock()
        .expect("shared Lean oracle mutex must not be poisoned")
        .step(request_id, &state);
    assert_eq!(actual, expected);
}

#[hegel::test(oracle_settings())]
fn generated_goto_slice_matches_complete_lean_successor(tc: TestCase) {
    let route = tc.draw(gs::integers::<u8>().min_value(0).max_value(8));
    let seed = tc.draw(gs::integers::<u32>());
    let payload = tc.draw(gs::integers::<u32>().min_value(0).max_value(0x00ff_ffff));
    let mut state = State::default();
    for (index, register) in state.regs[1..].iter_mut().enumerate() {
        *register = seed.rotate_left(index as u32);
    }
    for (index, byte) in state.mem.iter_mut().enumerate() {
        *byte = seed.wrapping_add(index as u32) as u8;
    }
    match route {
        0 => state.status = Status::Halted,
        1 => state.pc = 1,
        2 => state.pc = RAM_SIZE as u32,
        3 => state.mem[0] = u8::MAX,
        4 => state.mem[0] = 0,
        5 => {
            let aligned = payload & !3;
            state.mem[..4].copy_from_slice(&[
                6,
                aligned as u8,
                (aligned >> 8) as u8,
                (aligned >> 16) as u8,
            ]);
        }
        6 => {
            let misaligned = (payload & !3) | 2;
            state.mem[..4].copy_from_slice(&[
                6,
                misaligned as u8,
                (misaligned >> 8) as u8,
                (misaligned >> 16) as u8,
            ]);
        }
        7 => {
            state.pc = 4;
            state.mem[4..8].copy_from_slice(&[6, 0xfc, 0xff, 0xff]);
        }
        8 => state.mem[..4].copy_from_slice(&[6, 0, 0, 0]),
        _ => unreachable!("bounded generator produced an invalid route"),
    }

    let actual = step(&state);
    let request_id = NEXT_REQUEST_ID.fetch_add(1, Ordering::Relaxed);
    let expected = shared_oracle()
        .lock()
        .expect("shared Lean oracle mutex must not be poisoned")
        .step(request_id, &state);
    assert_eq!(actual, expected);
}

#[hegel::test(oracle_settings())]
fn generated_full_isa_step_matches_complete_lean_successor(tc: TestCase) {
    let route = tc.draw(gs::integers::<u8>().min_value(0).max_value(14));
    let seed = tc.draw(gs::integers::<u32>());
    let field_a = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let field_b = tc.draw(gs::integers::<u8>().min_value(0).max_value(7));
    let field_c = tc.draw(gs::integers::<u8>());
    let data_address = tc.draw(
        gs::integers::<u16>()
            .min_value(0)
            .max_value((RAM_SIZE - 1) as u16),
    );
    let mut state = State::default();
    state.regs[0] = seed;
    for (index, register) in state.regs[1..].iter_mut().enumerate() {
        *register = seed.rotate_left(index as u32);
    }
    for (index, byte) in state.mem.iter_mut().enumerate() {
        *byte = seed.wrapping_add(index as u32) as u8;
    }
    match route {
        0 => state.status = Status::Halted,
        1 => state.pc = 1,
        2 => state.pc = RAM_SIZE as u32,
        3 => state.mem[0] = u8::MAX,
        4 => state.mem[0] = 0,
        5 => state.mem[..4].copy_from_slice(&[1, field_a, field_b, field_c]),
        6 => state.mem[..4].copy_from_slice(&[2, field_a, field_b, field_c & 7]),
        7 => {
            if field_b != 0 {
                state.regs[field_b as usize] = u32::from(data_address);
            }
            state.mem[..4].copy_from_slice(&[3, field_a, field_b, 0]);
        }
        8 => {
            if field_b != 0 {
                state.regs[field_b as usize] = u32::from(data_address);
            }
            state.mem[..4].copy_from_slice(&[4, field_a, field_b, 0]);
        }
        9 => {
            if seed & 1 == 0 {
                if field_a != 0 {
                    state.regs[field_a as usize] = seed;
                }
                if field_b != 0 {
                    state.regs[field_b as usize] = seed;
                }
            }
            state.mem[..4].copy_from_slice(&[5, field_a, field_b, field_c]);
        }
        10 => state.mem[..4].copy_from_slice(&[6, field_a, field_b, field_c]),
        11 => state.mem[..4].copy_from_slice(&[7, field_a, field_b, field_c]),
        12 => state.mem[..4].copy_from_slice(&[8, field_a, field_b, field_c]),
        13 => state.mem[..4].copy_from_slice(&[9, field_a, field_b, field_c]),
        14 => state.mem[..4].copy_from_slice(&[10, field_a, field_b, field_c & 7]),
        _ => unreachable!("bounded generator produced an invalid route"),
    }

    let actual = step(&state);
    let request_id = NEXT_REQUEST_ID.fetch_add(1, Ordering::Relaxed);
    let expected = shared_oracle()
        .lock()
        .expect("shared Lean oracle mutex must not be poisoned")
        .step(request_id, &state);
    assert_eq!(actual, expected);
}
