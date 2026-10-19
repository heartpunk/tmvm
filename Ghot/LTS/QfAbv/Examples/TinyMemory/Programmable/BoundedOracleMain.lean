import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Bounded

/-!
Minimal persistent executable boundary for Rust differential testing.
-/

private def oracleRamSize : Nat := 1024

private def parseNat (field : String) : Except String Nat :=
  match field.toNat? with
  | some value => .ok value
  | none => .error "invalid-natural"

private def parseStatus (field : String) :
    Except String Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Bounded.Status := do
  match ← parseNat field with
  | 0 => .ok .running
  | 1 => .ok .halted
  | 2 => .ok (.stuck .invalidOpcode)
  | 3 => .ok (.stuck .invalidRegister)
  | 4 => .ok (.stuck .misalignedPc)
  | 5 => .ok (.stuck .misalignedTarget)
  | 6 => .ok (.stuck .outOfBounds)
  | _ => .error "invalid-status"

private def statusCode :
    Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Bounded.Status → Nat
  | .running => 0
  | .halted => 1
  | .stuck .invalidOpcode => 2
  | .stuck .invalidRegister => 3
  | .stuck .misalignedPc => 4
  | .stuck .misalignedTarget => 5
  | .stuck .outOfBounds => 6

private def regsOfValues (values : Array Nat) :
    Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Regs := fun index =>
  BitVec.ofNat 32 (values.getD index.toNat 0)

private def memOfValues (values : Array Nat) :
    Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Mem := fun address =>
  BitVec.ofNat 8 (values.getD address.toNat 0)

private def decodeState (fields : List String) :
    Except String Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Bounded.State := do
  match fields with
  | statusField :: pcField :: remaining =>
      let registerFields := remaining.take 8
      let memoryFields := remaining.drop 8
      if registerFields.length != 8 || memoryFields.length != oracleRamSize then
        throw "invalid-state-width"
      let status ← parseStatus statusField
      let pc ← parseNat pcField
      let registerValues ← registerFields.mapM parseNat
      let memoryValues ← memoryFields.mapM parseNat
      pure
        { status
          pc := BitVec.ofNat 32 pc
          regs := regsOfValues registerValues.toArray
          mem := memOfValues memoryValues.toArray }
  | _ => throw "invalid-state-width"

private def encodeState
    (state : Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Bounded.State) : String :=
  let registerFields :=
    (List.range 8).map fun index =>
      toString (state.regs (BitVec.ofNat 3 index)).toNat
  let memoryFields :=
    (List.range oracleRamSize).map fun address =>
      toString (state.mem (BitVec.ofNat 32 address)).toNat
  String.intercalate " "
    ([toString (statusCode state.status), toString state.pc.toNat] ++
      registerFields ++ memoryFields)

private def dispatchCode :
    Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Bounded.DispatchCase → Nat
  | .terminal => 0
  | .misalignedPc => 1
  | .fetchOutOfBounds => 2
  | .invalidOpcode => 3
  | .halt => 4
  | .handler .addi => 5
  | .handler .add => 6
  | .handler .lb => 7
  | .handler .sb => 8
  | .handler .beq => 9
  | .handler .goto => 10
  | .handler .slli => 11
  | .handler .srli => 12
  | .handler .srai => 13
  | .handler .mul => 14

private partial def runOracleLoop
    (input : IO.FS.Stream) (output : IO.FS.Stream) : IO UInt32 := do
  let line ← input.getLine
  if line.isEmpty then
    pure 0
  else
    match line.trimAscii.toString.splitOn " " with
    | ["PING", requestId, payload] =>
        output.putStrLn s!"PONG {requestId} {payload}"
        output.flush
        runOracleLoop input output
    | "ECHO" :: requestId :: fields =>
        match decodeState fields with
        | .ok state =>
            output.putStrLn s!"STATE {requestId} {encodeState state}"
            output.flush
            runOracleLoop input output
        | .error message =>
            output.putStrLn s!"ERR {requestId} {message}"
            output.flush
            runOracleLoop input output
    | "DISPATCH" :: requestId :: fields =>
        match decodeState fields with
        | .ok state =>
            let dispatch :=
              Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Bounded.dispatchCase
                oracleRamSize state
            output.putStrLn s!"DISPATCH {requestId} {dispatchCode dispatch}"
            output.flush
            runOracleLoop input output
        | .error message =>
            output.putStrLn s!"ERR {requestId} {message}"
            output.flush
            runOracleLoop input output
    | "STEP" :: requestId :: fields =>
        match decodeState fields with
        | .ok state =>
            match Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Bounded.step
                oracleRamSize state with
            | none =>
                output.putStrLn s!"STEP {requestId} NONE"
                output.flush
                runOracleLoop input output
            | some successor =>
                output.putStrLn s!"STEP {requestId} SOME {encodeState successor}"
                output.flush
                runOracleLoop input output
        | .error message =>
            output.putStrLn s!"ERR {requestId} {message}"
            output.flush
            runOracleLoop input output
    | ["QUIT"] =>
        output.putStrLn "BYE"
        output.flush
        pure 0
    | _ =>
        output.putStrLn "ERR malformed-request"
        output.flush
        runOracleLoop input output

def main : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  runOracleLoop input output
