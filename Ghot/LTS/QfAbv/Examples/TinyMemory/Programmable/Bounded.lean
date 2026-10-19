import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Concrete

/-!
Bounded concrete TinyMemory substrate.

Stage 2.1 defines only bounded status/domain infrastructure. It deliberately
stops before bounded pre-dispatch or step semantics; those begin in Stage 2.2.
-/

namespace Ghot
namespace LTS
namespace QfAbv

namespace Examples
namespace TinyMemory
namespace Programmable
namespace Bounded

/-- Bounded stuck reasons preserve every existing programmable stuck reason and
add exactly one domain-specific reason: out-of-bounds memory/address access. -/
inductive StuckReason where
  | invalidOpcode
  | invalidRegister
  | misalignedPc
  | misalignedTarget
  | outOfBounds
  deriving DecidableEq, Repr

namespace StuckReason

/-- Embed existing unbounded programmable stuck reasons into bounded reasons. -/
def ofProgrammable : Programmable.StuckReason → StuckReason
  | .invalidOpcode => .invalidOpcode
  | .invalidRegister => .invalidRegister
  | .misalignedPc => .misalignedPc
  | .misalignedTarget => .misalignedTarget

/-- Project bounded stuck reasons back to unbounded reasons when possible.
`outOfBounds` has no unbounded counterpart. -/
def toProgrammable? : StuckReason → Option Programmable.StuckReason
  | .invalidOpcode => some .invalidOpcode
  | .invalidRegister => some .invalidRegister
  | .misalignedPc => some .misalignedPc
  | .misalignedTarget => some .misalignedTarget
  | .outOfBounds => none

/-- Mapping an existing unbounded stuck reason into bounded form and back
preserves it exactly. -/
theorem toProgrammable?_ofProgrammable (r : Programmable.StuckReason) :
    (ofProgrammable r).toProgrammable? = some r := by
  cases r <;> rfl

/-- `outOfBounds` is the only bounded stuck reason with no unbounded counterpart. -/
theorem toProgrammable?_none_iff (r : StuckReason) :
    r.toProgrammable? = none ↔ r = .outOfBounds := by
  cases r <;> simp [toProgrammable?]

end StuckReason

/-- Bounded machine status mirrors programmable status, but with bounded stuck
reasons. -/
inductive Status where
  | running
  | halted
  | stuck (reason : StuckReason)
  deriving DecidableEq, Repr

namespace Status

/-- Embed existing programmable statuses into bounded statuses. -/
def ofProgrammable : Programmable.Status → Status
  | .running => .running
  | .halted => .halted
  | .stuck reason => .stuck (StuckReason.ofProgrammable reason)

/-- Project bounded statuses back to programmable statuses when possible.
A state stuck because of `.outOfBounds` has no unbounded counterpart. -/
def toProgrammable? : Status → Option Programmable.Status
  | .running => some .running
  | .halted => some .halted
  | .stuck reason =>
      match reason.toProgrammable? with
      | some reason => some (.stuck reason)
      | none => none

/-- Mapping an existing programmable status into bounded form and back preserves
it exactly. -/
theorem toProgrammable?_ofProgrammable (status : Programmable.Status) :
    (ofProgrammable status).toProgrammable? = some status := by
  cases status with
  | running => rfl
  | halted => rfl
  | stuck reason =>
      simp [ofProgrammable, toProgrammable?, StuckReason.toProgrammable?_ofProgrammable]

/-- `.stuck .outOfBounds` is the only bounded status with no unbounded
counterpart. -/
theorem toProgrammable?_none_iff (status : Status) :
    status.toProgrammable? = none ↔ status = .stuck .outOfBounds := by
  cases status with
  | running => simp [toProgrammable?]
  | halted => simp [toProgrammable?]
  | stuck reason =>
      cases reason <;> simp [toProgrammable?, StuckReason.toProgrammable?]

end Status

/-- Unsigned bounded-domain predicate for byte addresses. -/
def Domain (N : Nat) (addr : Programmable.Addr) : Prop :=
  addr.toNat < N

/-- Boolean executable form of `Domain`. -/
def inDomain (N : Nat) (addr : Programmable.Addr) : Bool :=
  decide (addr.toNat < N)

/-- Boolean/propositional correspondence for the unsigned domain check. -/
theorem inDomain_iff (N : Nat) (addr : Programmable.Addr) :
    inDomain N addr = true ↔ Domain N addr := by
  simp [inDomain, Domain]

/-- The four byte addresses needed to fetch one fixed-width instruction.
Address arithmetic is `BitVec` arithmetic, so the offsets wrap modulo `2^32`. -/
def fetchAddrs (pc : Programmable.Addr) : List Programmable.Addr :=
  [ pc
  , pc + 1#Programmable.addrWidth
  , pc + 2#Programmable.addrWidth
  , pc + 3#Programmable.addrWidth
  ]

/-- Boolean check that all four instruction-fetch byte addresses are in-domain. -/
def fetchInDomain (N : Nat) (pc : Programmable.Addr) : Bool :=
  (fetchAddrs pc).all (fun addr => inDomain N addr)

/-- Definitional shape of the instruction-fetch address set. -/
theorem fetchAddrs_eq (pc : Programmable.Addr) :
    fetchAddrs pc =
      [ pc
      , pc + 1#Programmable.addrWidth
      , pc + 2#Programmable.addrWidth
      , pc + 3#Programmable.addrWidth
      ] := rfl

/-- The bounded fetch-address set agrees with the existing programmable
instruction-field address helper. -/
theorem fetchAddrs_eq_pcFieldAddrs (pc : Programmable.Addr) :
    fetchAddrs pc =
      [ Programmable.pcFieldAddr pc 0
      , Programmable.pcFieldAddr pc 1
      , Programmable.pcFieldAddr pc 2
      , Programmable.pcFieldAddr pc 3
      ] := by
  simp [fetchAddrs, Programmable.pcFieldAddr]

/-- Boolean/propositional correspondence for the fetch-domain check. -/
theorem fetchInDomain_iff (N : Nat) (pc : Programmable.Addr) :
    fetchInDomain N pc = true ↔
      ∀ addr, addr ∈ fetchAddrs pc → Domain N addr := by
  simp [fetchInDomain, List.all_eq_true, inDomain_iff]

/-- If a fetch is in-domain, the opcode byte address is in-domain. -/
theorem fetchInDomain_pc {N : Nat} {pc : Programmable.Addr}
    (h : fetchInDomain N pc = true) : Domain N pc := by
  exact (fetchInDomain_iff N pc).1 h pc (by simp [fetchAddrs])

/-- If a fetch is in-domain, the first operand byte address is in-domain. -/
theorem fetchInDomain_pc_plus1 {N : Nat} {pc : Programmable.Addr}
    (h : fetchInDomain N pc = true) :
    Domain N (pc + 1#Programmable.addrWidth) := by
  exact (fetchInDomain_iff N pc).1 h (pc + 1#Programmable.addrWidth) (by simp [fetchAddrs])

/-- If a fetch is in-domain, the second operand byte address is in-domain. -/
theorem fetchInDomain_pc_plus2 {N : Nat} {pc : Programmable.Addr}
    (h : fetchInDomain N pc = true) :
    Domain N (pc + 2#Programmable.addrWidth) := by
  exact (fetchInDomain_iff N pc).1 h (pc + 2#Programmable.addrWidth) (by simp [fetchAddrs])

/-- If a fetch is in-domain, the third operand byte address is in-domain. -/
theorem fetchInDomain_pc_plus3 {N : Nat} {pc : Programmable.Addr}
    (h : fetchInDomain N pc = true) :
    Domain N (pc + 3#Programmable.addrWidth) := by
  exact (fetchInDomain_iff N pc).1 h (pc + 3#Programmable.addrWidth) (by simp [fetchAddrs])


/-! ## Bounded pre-dispatch substrate -/

/-- Bounded concrete state. This mirrors `Concrete.State` while replacing the
status/control component with bounded status. The register and memory carriers
remain the programmable QF_ABV carriers. -/
structure State where
  status : Status
  pc : Programmable.Addr
  regs : Programmable.Regs
  mem : Programmable.Mem

/-! ## Bounded/concrete state bridge -/

/-- Inject an unbounded concrete state into bounded state space.

The bridge preserves `pc`, registers, and memory exactly, and maps concrete
status through the bounded status embedding. -/
def ofConcrete (s : Concrete.State) : State :=
  { status := Status.ofProgrammable s.status
    pc := s.pc
    regs := s.regs
    mem := s.mem }

/-- Project a bounded state back to concrete state space when it has a concrete
status counterpart. The bounded-only `.outOfBounds` stuck state has no concrete
projection. -/
def toConcrete? (s : State) : Option Concrete.State :=
  match s.status.toProgrammable? with
  | some status => some { status := status, pc := s.pc, regs := s.regs, mem := s.mem }
  | none => none

@[simp] theorem ofConcrete_status (s : Concrete.State) :
    (ofConcrete s).status = Status.ofProgrammable s.status := rfl

@[simp] theorem ofConcrete_pc (s : Concrete.State) :
    (ofConcrete s).pc = s.pc := rfl

@[simp] theorem ofConcrete_regs (s : Concrete.State) :
    (ofConcrete s).regs = s.regs := rfl

@[simp] theorem ofConcrete_mem (s : Concrete.State) :
    (ofConcrete s).mem = s.mem := rfl

@[simp] theorem toConcrete?_ofConcrete (s : Concrete.State) :
    toConcrete? (ofConcrete s) = some s := by
  cases s
  simp [ofConcrete, toConcrete?, Status.toProgrammable?_ofProgrammable]

/-- A bounded state fails to project back to concrete state exactly when it is
stuck for the bounded-only out-of-bounds reason. -/
theorem toConcrete?_none_iff (s : State) :
    toConcrete? s = none ↔ s.status = .stuck .outOfBounds := by
  cases s with
  | mk status pc regs mem =>
      rw [← Status.toProgrammable?_none_iff status]
      constructor
      · intro h
        cases hStatus : status.toProgrammable? <;> simp [toConcrete?, hStatus] at h ⊢
      · intro h
        simp [toConcrete?, h]

/-- The concrete-to-bounded state injection is injective. -/
theorem ofConcrete_injective : Function.Injective ofConcrete := by
  intro s t h
  have h' := congrArg toConcrete? h
  simpa using h'

/-- Status-level terminal predicate for bounded states. -/
def terminalStatus : Status → Bool
  | .running => false
  | .halted => true
  | .stuck _ => true

/-- State-level terminal predicate for bounded states. -/
def terminal (s : State) : Bool :=
  terminalStatus s.status

@[simp] theorem terminalStatus_running :
    terminalStatus Status.running = false := rfl

@[simp] theorem terminalStatus_halted :
    terminalStatus Status.halted = true := rfl

@[simp] theorem terminalStatus_stuck (reason : StuckReason) :
    terminalStatus (Status.stuck reason) = true := rfl

/-- Replace only the status component of a bounded state. -/
def withStatus (s : State) (status : Status) : State :=
  { s with status := status }

/-- Bounded halted successor used by pre-dispatch `HALT`. -/
def haltedState (s : State) : State :=
  withStatus s .halted

/-- Bounded stuck successor used by pre-dispatch errors. -/
def stuckState (s : State) (reason : StuckReason) : State :=
  withStatus s (.stuck reason)

/-- Opcode byte view for bounded states. Bounded dispatch only inspects this
after the fetch-domain check succeeds. -/
def opByte (s : State) : Programmable.Byte :=
  Programmable.opByte s.mem s.pc

/-- First instruction operand byte view for bounded states. This mirrors
`Concrete.fieldA`. -/
def fieldA (s : State) : Programmable.Byte :=
  Programmable.fieldA s.mem s.pc

/-- Second instruction operand byte view for bounded states. This mirrors
`Concrete.fieldB`. -/
def fieldB (s : State) : Programmable.Byte :=
  Programmable.fieldB s.mem s.pc

/-- Third instruction operand byte view for bounded states. This mirrors
`Concrete.fieldC`. -/
def fieldC (s : State) : Programmable.Byte :=
  Programmable.fieldC s.mem s.pc

/-- Bounded LB register-field validity. Field A is `rd`; field B is `rs1`. -/
def lbRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s)

/-- Bounded SB register-field validity. Field A is `rs2`; field B is `rs1`. -/
def sbRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s)

/-- Bounded ADDI register-field validity. Field A is `rd`; field B is `rs1`. -/
def addiRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s)

/-- Bounded SLLI register-field validity. Field A is `rd`; field B is `rs1`. -/
def slliRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s)

/-- Bounded SRLI register-field validity. Field A is `rd`; field B is `rs1`. -/
def srliRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s)

/-- Bounded SRAI register-field validity. Field A is `rd`; field B is `rs1`. -/
def sraiRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s)

/-- Bounded ADD register-field validity. Field A is `rd`; field B is `rs1`;
field C is `rs2`. -/
def addRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s) &&
      Programmable.validRegisterByte (fieldC s)

/-- Bounded MUL register-field validity. Field A is `rd`; field B is `rs1`;
field C is `rs2`. -/
def mulRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s) &&
      Programmable.validRegisterByte (fieldC s)

/-- Bounded BEQ register-field validity. Field A is `rs1`; field B is `rs2`. -/
def beqRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s)

/-- Bounded pre-dispatch cases before ordinary opcode semantics. -/
inductive DispatchCase where
  | terminal
  | misalignedPc
  | fetchOutOfBounds
  | invalidOpcode
  | halt
  | handler (kind : Concrete.HandlerKind)
  deriving DecidableEq, Repr

/-- Bounded pre-dispatch priority.

For running states, alignment is checked before bounded fetch-domain membership;
fetch-domain failure is checked before opcode decode. -/
def dispatchCase (N : Nat) (s : State) : DispatchCase :=
  match s.status with
  | .halted => .terminal
  | .stuck _ => .terminal
  | .running =>
      if Programmable.pcAligned s.pc then
        if fetchInDomain N s.pc then
          if Programmable.validOpcodeByte (opByte s) then
            if opByte s = Programmable.haltOpcode then
              .halt
            else
              match Concrete.handlerKindOfOpcode? (opByte s) with
              | some kind => .handler kind
              | none => .invalidOpcode
          else
            .invalidOpcode
        else
          .fetchOutOfBounds
      else
        .misalignedPc

/-- Ordinary bounded opcode handlers are introduced in later commits. The family
is total so `stepWithHandlers` reserves `none` for already-terminal inputs. -/
structure HandlerFamily where
  addi : State → State
  add : State → State
  lb : State → State
  sb : State → State
  beq : State → State
  goto : State → State
  slli : State → State
  srli : State → State
  srai : State → State
  mul : State → State

/-- Apply the selected bounded ordinary opcode handler. -/
def HandlerFamily.apply (handlers : HandlerFamily) : Concrete.HandlerKind → State → State
  | .addi => handlers.addi
  | .add => handlers.add
  | .lb => handlers.lb
  | .sb => handlers.sb
  | .beq => handlers.beq
  | .goto => handlers.goto
  | .slli => handlers.slli
  | .srli => handlers.srli
  | .srai => handlers.srai
  | .mul => handlers.mul

/-- Executable-step function shape for bounded states. -/
abbrev StepFn := State → Option State

/-- Relational view of a bounded executable step function. -/
def StepOf (step : StepFn) (s t : State) : Prop :=
  step s = some t

/-- Terminal/non-step view of a bounded executable step function. -/
def TerminalOf (step : StepFn) (s : State) : Prop :=
  step s = none

/-- Bounded pre-dispatch composed with a supplied ordinary-handler family. This
is not the final bounded step; final handler assembly starts after the bounded
opcode handlers land. -/
def stepWithHandlers (N : Nat) (handlers : HandlerFamily) : StepFn := fun s =>
  match dispatchCase N s with
  | .terminal => none
  | .misalignedPc => some (stuckState s .misalignedPc)
  | .fetchOutOfBounds => some (stuckState s .outOfBounds)
  | .invalidOpcode => some (stuckState s .invalidOpcode)
  | .halt => some (haltedState s)
  | .handler kind => some (handlers.apply kind s)

/-- A bounded pre-dispatch step returns `none` exactly for already-terminal
inputs. -/
theorem stepWithHandlers_none_iff_dispatch_terminal
    (N : Nat) (handlers : HandlerFamily) (s : State) :
    stepWithHandlers N handlers s = none ↔ dispatchCase N s = .terminal := by
  generalize hcase : dispatchCase N s = c
  cases c <;> simp [stepWithHandlers, hcase, HandlerFamily.apply]

/-- Bounded pre-dispatch terminal cases are exactly already-terminal states. -/
theorem dispatchCase_terminal_iff (N : Nat) (s : State) :
    dispatchCase N s = .terminal ↔ terminal s = true := by
  cases s with
  | mk status pc regs mem =>
      cases status with
      | running =>
          constructor
          · intro h
            unfold dispatchCase at h
            by_cases hAlign : Programmable.pcAligned pc = true
            · simp [hAlign] at h
              by_cases hFetch : fetchInDomain N pc = true
              · simp [hFetch] at h
                by_cases hValid : Programmable.validOpcodeByte
                    (opByte ({ status := Status.running, pc := pc, regs := regs, mem := mem } : State)) = true
                · simp [hValid] at h
                  by_cases hHalt : opByte
                      ({ status := Status.running, pc := pc, regs := regs, mem := mem } : State) =
                      Programmable.haltOpcode
                  · simp [hHalt] at h
                  · cases hKind : Concrete.handlerKindOfOpcode?
                        (opByte ({ status := Status.running, pc := pc, regs := regs, mem := mem } : State)) <;>
                      simp [hHalt, hKind] at h
                · simp [hValid] at h
              · simp [hFetch] at h
            · simp [hAlign] at h
          · intro h
            simp [terminal, terminalStatus] at h
      | halted => simp [dispatchCase, terminal, terminalStatus]
      | stuck reason => simp [dispatchCase, terminal, terminalStatus]

/-- Bounded pre-dispatch terminal/non-step cases are exactly already-terminal states. -/
theorem stepWithHandlers_terminal_iff
    (N : Nat) (handlers : HandlerFamily) (s : State) :
    TerminalOf (stepWithHandlers N handlers) s ↔ terminal s = true := by
  change stepWithHandlers N handlers s = none ↔ terminal s = true
  rw [stepWithHandlers_none_iff_dispatch_terminal, dispatchCase_terminal_iff]

/-- Bounded pre-dispatch handles misaligned pcs through `.misalignedPc`. -/
theorem stepWithHandlers_misaligned
    (N : Nat) (handlers : HandlerFamily) (s : State)
    (h : dispatchCase N s = .misalignedPc) :
    stepWithHandlers N handlers s = some (stuckState s .misalignedPc) := by
  simp [stepWithHandlers, h]

/-- Bounded pre-dispatch handles fetch-domain failure through `.outOfBounds`. -/
theorem stepWithHandlers_fetchOutOfBounds
    (N : Nat) (handlers : HandlerFamily) (s : State)
    (h : dispatchCase N s = .fetchOutOfBounds) :
    stepWithHandlers N handlers s = some (stuckState s .outOfBounds) := by
  simp [stepWithHandlers, h]

/-- Bounded pre-dispatch handles invalid opcodes through `.invalidOpcode`. -/
theorem stepWithHandlers_invalidOpcode
    (N : Nat) (handlers : HandlerFamily) (s : State)
    (h : dispatchCase N s = .invalidOpcode) :
    stepWithHandlers N handlers s = some (stuckState s .invalidOpcode) := by
  simp [stepWithHandlers, h]

/-- Bounded pre-dispatch handles HALT through `.halted`. -/
theorem stepWithHandlers_halt
    (N : Nat) (handlers : HandlerFamily) (s : State)
    (h : dispatchCase N s = .halt) :
    stepWithHandlers N handlers s = some (haltedState s) := by
  simp [stepWithHandlers, h]

/-- Bounded pre-dispatch delegates ordinary opcode cases to the selected handler. -/
theorem stepWithHandlers_handler
    (N : Nat) (handlers : HandlerFamily) (s : State) (kind : Concrete.HandlerKind)
    (h : dispatchCase N s = .handler kind) :
    stepWithHandlers N handlers s = some (handlers.apply kind s) := by
  simp [stepWithHandlers, h]

/-- Misaligned pc wins over fetch out-of-bounds. -/
theorem dispatchCase_misaligned_of_running
    (N : Nat) (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = false) :
    dispatchCase N s = .misalignedPc := by
  cases s with
  | mk status pc regs mem =>
      cases status <;> simp [dispatchCase] at hStatus ⊢
      simp [hAlign]

/-- Fetch out-of-bounds wins before opcode decode. -/
theorem dispatchCase_fetchOutOfBounds_of_running
    (N : Nat) (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = false) :
    dispatchCase N s = .fetchOutOfBounds := by
  cases s with
  | mk status pc regs mem =>
      cases status <;> simp [dispatchCase] at hStatus ⊢
      simp [hAlign, hFetch]

/-- Invalid opcode is reported only after successful aligned fetch. -/
theorem dispatchCase_invalidOpcode_of_running
    (N : Nat) (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hValid : Programmable.validOpcodeByte (opByte s) = false) :
    dispatchCase N s = .invalidOpcode := by
  cases s with
  | mk status pc regs mem =>
      cases status <;> simp [dispatchCase, opByte] at hStatus ⊢
      have hValid' : Programmable.validOpcodeByte (Programmable.opByte mem pc) = false := by
        simpa [opByte] using hValid
      simp [hAlign, hFetch, hValid']

/-- HALT is selected only after successful aligned fetch. -/
theorem dispatchCase_halt_of_running
    (N : Nat) (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : opByte s = Programmable.haltOpcode) :
    dispatchCase N s = .halt := by
  cases s with
  | mk status pc regs mem =>
      cases status <;> simp [dispatchCase, opByte] at hStatus ⊢
      have hOp' : Programmable.opByte mem pc = Programmable.haltOpcode := by
        simpa [opByte] using hOp
      simp [hAlign, hFetch, hOp']
      rfl

/-! ## Required-address predicates -/

/-- State-shaped fetch-address requirements for one bounded step. -/
def requiredFetchAddrs (s : State) : List Programmable.Addr :=
  fetchAddrs s.pc

/-- Definitional shape of bounded required fetch addresses. -/
theorem requiredFetchAddrs_eq (s : State) :
    requiredFetchAddrs s =
      [ s.pc
      , s.pc + 1#Programmable.addrWidth
      , s.pc + 2#Programmable.addrWidth
      , s.pc + 3#Programmable.addrWidth
      ] := by
  simp [requiredFetchAddrs, fetchAddrs]

/-- Required fetch addresses are in-domain exactly when bounded fetch succeeds. -/
theorem requiredFetchAddrs_inDomain_iff (N : Nat) (s : State) :
    (∀ addr, addr ∈ requiredFetchAddrs s → Domain N addr) ↔
      fetchInDomain N s.pc = true := by
  constructor
  · intro h
    exact (fetchInDomain_iff N s.pc).2 (by simpa [requiredFetchAddrs] using h)
  · intro h
    exact (by simpa [requiredFetchAddrs] using (fetchInDomain_iff N s.pc).1 h)

/-- Data address read by a valid-register LB handler. -/
def lbDataAddr (s : State) : Programmable.Addr :=
  Programmable.lbAddr s.regs s.mem s.pc

/-- Data address written by a valid-register SB handler. -/
def sbDataAddr (s : State) : Programmable.Addr :=
  Programmable.sbAddr s.regs s.mem s.pc

/-- Optional data-address requirement for ordinary opcode handlers.

LB/SB data addresses are required only after their register fields are valid.
This preserves `.invalidRegister` priority over data-domain failure. -/
def requiredDataAddr? : Concrete.HandlerKind → State → Option Programmable.Addr
  | .addi, _ => none
  | .add, _ => none
  | .lb, s => if lbRegistersValid s then some (lbDataAddr s) else none
  | .sb, s => if sbRegistersValid s then some (sbDataAddr s) else none
  | .beq, _ => none
  | .goto, _ => none
  | .slli, _ => none
  | .srli, _ => none
  | .srai, _ => none
  | .mul, _ => none

@[simp] theorem requiredDataAddr?_addi (s : State) :
    requiredDataAddr? .addi s = none := rfl

@[simp] theorem requiredDataAddr?_add (s : State) :
    requiredDataAddr? .add s = none := rfl

theorem requiredDataAddr?_lb_valid
    (s : State) (h : lbRegistersValid s = true) :
    requiredDataAddr? .lb s = some (lbDataAddr s) := by
  simp [requiredDataAddr?, h]

theorem requiredDataAddr?_lb_invalid
    (s : State) (h : lbRegistersValid s = false) :
    requiredDataAddr? .lb s = none := by
  simp [requiredDataAddr?, h]

theorem requiredDataAddr?_sb_valid
    (s : State) (h : sbRegistersValid s = true) :
    requiredDataAddr? .sb s = some (sbDataAddr s) := by
  simp [requiredDataAddr?, h]

theorem requiredDataAddr?_sb_invalid
    (s : State) (h : sbRegistersValid s = false) :
    requiredDataAddr? .sb s = none := by
  simp [requiredDataAddr?, h]

@[simp] theorem requiredDataAddr?_beq (s : State) :
    requiredDataAddr? .beq s = none := rfl

@[simp] theorem requiredDataAddr?_goto (s : State) :
    requiredDataAddr? .goto s = none := rfl

@[simp] theorem requiredDataAddr?_slli (s : State) :
    requiredDataAddr? .slli s = none := rfl

@[simp] theorem requiredDataAddr?_srli (s : State) :
    requiredDataAddr? .srli s = none := rfl

@[simp] theorem requiredDataAddr?_srai (s : State) :
    requiredDataAddr? .srai s = none := rfl

@[simp] theorem requiredDataAddr?_mul (s : State) :
    requiredDataAddr? .mul s = none := rfl

/-- Executable check that any required data address for `kind` is in-domain. -/
def requiredDataInDomain (N : Nat) (kind : Concrete.HandlerKind) (s : State) : Bool :=
  match requiredDataAddr? kind s with
  | some addr => inDomain N addr
  | none => true

/-- Boolean/propositional correspondence for optional data-address domain checks. -/
theorem requiredDataInDomain_iff (N : Nat) (kind : Concrete.HandlerKind) (s : State) :
    requiredDataInDomain N kind s = true ↔
      ∀ addr, requiredDataAddr? kind s = some addr → Domain N addr := by
  unfold requiredDataInDomain
  cases h : requiredDataAddr? kind s with
  | none => simp
  | some addr => simp [inDomain_iff]

/-- Valid-register LB required-data check implies the LB data address is in-domain. -/
theorem lbDataAddr_domain_of_required
    (N : Nat) (s : State)
    (hRegs : lbRegistersValid s = true)
    (h : requiredDataInDomain N .lb s = true) :
    Domain N (lbDataAddr s) := by
  exact (requiredDataInDomain_iff N .lb s).1 h
    (lbDataAddr s) (requiredDataAddr?_lb_valid s hRegs)

/-- Valid-register SB required-data check implies the SB data address is in-domain. -/
theorem sbDataAddr_domain_of_required
    (N : Nat) (s : State)
    (hRegs : sbRegistersValid s = true)
    (h : requiredDataInDomain N .sb s = true) :
    Domain N (sbDataAddr s) := by
  exact (requiredDataInDomain_iff N .sb s).1 h
    (sbDataAddr s) (requiredDataAddr?_sb_valid s hRegs)

/-- Required addresses for an ordinary handler once bounded dispatch reaches it. -/
def requiredAddressesForHandler (kind : Concrete.HandlerKind) (s : State) :
    List Programmable.Addr :=
  requiredFetchAddrs s ++ Option.toList (requiredDataAddr? kind s)

/-- A BEQ handler contributes no required target address beyond instruction fetch. -/
theorem requiredAddressesForHandler_beq_eq_fetch (s : State) :
    requiredAddressesForHandler .beq s = requiredFetchAddrs s := by
  simp [requiredAddressesForHandler]

/-- A GOTO handler contributes no required target address beyond instruction fetch. -/
theorem requiredAddressesForHandler_goto_eq_fetch (s : State) :
    requiredAddressesForHandler .goto s = requiredFetchAddrs s := by
  simp [requiredAddressesForHandler]

/-- A SLLI handler contributes no required data address beyond instruction fetch. -/
theorem requiredAddressesForHandler_slli_eq_fetch (s : State) :
    requiredAddressesForHandler .slli s = requiredFetchAddrs s := by
  simp [requiredAddressesForHandler]

/-- A SRLI handler contributes no required data address beyond instruction fetch. -/
theorem requiredAddressesForHandler_srli_eq_fetch (s : State) :
    requiredAddressesForHandler .srli s = requiredFetchAddrs s := by
  simp [requiredAddressesForHandler]

/-- A SRAI handler contributes no required data address beyond instruction fetch. -/
theorem requiredAddressesForHandler_srai_eq_fetch (s : State) :
    requiredAddressesForHandler .srai s = requiredFetchAddrs s := by
  simp [requiredAddressesForHandler]

theorem requiredAddressesForHandler_mul_eq_fetch (s : State) :
    requiredAddressesForHandler .mul s = requiredFetchAddrs s := by
  simp [requiredAddressesForHandler]

/-- An ADDI handler contributes no required data address beyond instruction fetch. -/
theorem requiredAddressesForHandler_addi_eq_fetch (s : State) :
    requiredAddressesForHandler .addi s = requiredFetchAddrs s := by
  simp [requiredAddressesForHandler]

/-- An ADD handler contributes no required data address beyond instruction fetch. -/
theorem requiredAddressesForHandler_add_eq_fetch (s : State) :
    requiredAddressesForHandler .add s = requiredFetchAddrs s := by
  simp [requiredAddressesForHandler]

/-- Priority-aware required addresses for one bounded pre-dispatch step. -/
def requiredAddresses (N : Nat) (s : State) : List Programmable.Addr :=
  match dispatchCase N s with
  | .terminal => []
  | .misalignedPc => []
  | .fetchOutOfBounds => requiredFetchAddrs s
  | .invalidOpcode => requiredFetchAddrs s
  | .halt => requiredFetchAddrs s
  | .handler kind => requiredAddressesForHandler kind s

/-- Required addresses are empty for already-terminal bounded inputs. -/
theorem requiredAddresses_terminal
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .terminal) :
    requiredAddresses N s = [] := by
  simp [requiredAddresses, hDispatch]

/-- Misaligned pc has priority over fetch-domain failure, so it contributes no
required addresses to the current step. -/
theorem requiredAddresses_misalignedPc
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .misalignedPc) :
    requiredAddresses N s = [] := by
  simp [requiredAddresses, hDispatch]

/-- Selected fetch-domain failure requires exactly the four fetch addresses. -/
theorem requiredAddresses_fetchOutOfBounds
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .fetchOutOfBounds) :
    requiredAddresses N s = requiredFetchAddrs s := by
  simp [requiredAddresses, hDispatch]

/-- Invalid opcode is selected only after fetch has been required. -/
theorem requiredAddresses_invalidOpcode
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .invalidOpcode) :
    requiredAddresses N s = requiredFetchAddrs s := by
  simp [requiredAddresses, hDispatch]

/-- HALT is selected only after fetch has been required. -/
theorem requiredAddresses_halt
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .halt) :
    requiredAddresses N s = requiredFetchAddrs s := by
  simp [requiredAddresses, hDispatch]

/-- Handler dispatch uses the handler-specific required-address shape. -/
theorem requiredAddresses_handler
    {N : Nat} {s : State} {kind : Concrete.HandlerKind}
    (hDispatch : dispatchCase N s = .handler kind) :
    requiredAddresses N s = requiredAddressesForHandler kind s := by
  simp [requiredAddresses, hDispatch]

/-- Invalid-register LB does not require its data address. -/
theorem requiredAddresses_lb_invalidRegister
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .handler .lb)
    (hRegs : lbRegistersValid s = false) :
    requiredAddresses N s = requiredFetchAddrs s := by
  simp [requiredAddresses, hDispatch, requiredAddressesForHandler,
    requiredDataAddr?_lb_invalid s hRegs]

/-- Invalid-register SB does not require its data address. -/
theorem requiredAddresses_sb_invalidRegister
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .handler .sb)
    (hRegs : sbRegistersValid s = false) :
    requiredAddresses N s = requiredFetchAddrs s := by
  simp [requiredAddresses, hDispatch, requiredAddressesForHandler,
    requiredDataAddr?_sb_invalid s hRegs]

/-- BEQ target addresses are not required by the current BEQ step. -/
theorem requiredAddresses_beq
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .handler .beq) :
    requiredAddresses N s = requiredFetchAddrs s := by
  simp [requiredAddresses, hDispatch, requiredAddressesForHandler_beq_eq_fetch]

/-- Propositional list-domain predicate. -/
def addressesInDomain (N : Nat) (addrs : List Programmable.Addr) : Prop :=
  ∀ addr, addr ∈ addrs → Domain N addr

/-- Executable list-domain predicate. -/
def addressesInDomainBool (N : Nat) (addrs : List Programmable.Addr) : Bool :=
  addrs.all (fun addr => inDomain N addr)

/-- Boolean/propositional correspondence for address-list domain checks. -/
theorem addressesInDomainBool_iff (N : Nat) (addrs : List Programmable.Addr) :
    addressesInDomainBool N addrs = true ↔ addressesInDomain N addrs := by
  simp [addressesInDomainBool, addressesInDomain, List.all_eq_true, inDomain_iff]

/-- Executable required-address domain check for the current bounded step. -/
def requiredAddressesInDomain (N : Nat) (s : State) : Bool :=
  addressesInDomainBool N (requiredAddresses N s)

/-- Boolean/propositional correspondence for required-address domain checks. -/
theorem requiredAddressesInDomain_iff (N : Nat) (s : State) :
    requiredAddressesInDomain N s = true ↔
      addressesInDomain N (requiredAddresses N s) := by
  exact addressesInDomainBool_iff N (requiredAddresses N s)

/-- Required-address side conditions imply fetch-domain success whenever the
selected required-address shape is exactly the fetch-byte list. -/
theorem fetchInDomain_of_requiredAddresses_eq_fetch
    {N : Nat} {s : State}
    (hShape : requiredAddresses N s = requiredFetchAddrs s)
    (hReq : addressesInDomain N (requiredAddresses N s)) :
    fetchInDomain N s.pc = true := by
  apply (requiredFetchAddrs_inDomain_iff N s).1
  intro addr hAddr
  apply hReq addr
  simpa [hShape] using hAddr

/-- Fetch-domain failure can be read back from the selected dispatch case. -/
theorem fetchInDomain_false_of_dispatchCase_fetchOutOfBounds
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .fetchOutOfBounds) :
    fetchInDomain N s.pc = false := by
  cases s with
  | mk status pc regs mem =>
      cases status <;> simp [dispatchCase] at hDispatch
      by_cases hAlign : Programmable.pcAligned pc = true
      · simp [hAlign] at hDispatch
        by_cases hFetch : fetchInDomain N pc = true
        · simp [hFetch] at hDispatch
          by_cases hValid : Programmable.validOpcodeByte
              (opByte ({ status := Status.running, pc := pc, regs := regs, mem := mem } : State)) = true
          · simp [hValid] at hDispatch
            by_cases hHalt : opByte
                ({ status := Status.running, pc := pc, regs := regs, mem := mem } : State) =
                Programmable.haltOpcode
            · simp [hHalt] at hDispatch
            · cases hKind : Concrete.handlerKindOfOpcode?
                  (opByte ({ status := Status.running, pc := pc, regs := regs, mem := mem } : State)) <;>
                simp [hHalt, hKind] at hDispatch
          · simp [hValid] at hDispatch
        · cases hFetchValue : fetchInDomain N pc <;> simp [hFetchValue] at hFetch ⊢
      · simp [hAlign] at hDispatch

/-- Transparent selected out-of-bounds cases for the current bounded step.

These are exactly the cases that may produce the bounded-only `.outOfBounds`
status: pre-dispatch fetch OOB, valid-register LB data OOB, and valid-register
SB data OOB. -/
def selectedOob (N : Nat) (s : State) : Prop :=
  dispatchCase N s = .fetchOutOfBounds ∨
    (dispatchCase N s = .handler .lb ∧
      lbRegistersValid s = true ∧
      inDomain N (lbDataAddr s) = false) ∨
    (dispatchCase N s = .handler .sb ∧
      sbRegistersValid s = true ∧
      inDomain N (sbDataAddr s) = false)

/-- Fetch-domain failure is a selected OOB case. -/
theorem selectedOob_fetch
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .fetchOutOfBounds) :
    selectedOob N s :=
  Or.inl hDispatch

/-- Valid-register LB data-domain failure is a selected OOB case. -/
theorem selectedOob_lb_data
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .handler .lb)
    (hRegs : lbRegistersValid s = true)
    (hData : inDomain N (lbDataAddr s) = false) :
    selectedOob N s :=
  Or.inr (Or.inl ⟨hDispatch, hRegs, hData⟩)

/-- Valid-register SB data-domain failure is a selected OOB case. -/
theorem selectedOob_sb_data
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .handler .sb)
    (hRegs : sbRegistersValid s = true)
    (hData : inDomain N (sbDataAddr s) = false) :
    selectedOob N s :=
  Or.inr (Or.inr ⟨hDispatch, hRegs, hData⟩)

/-- Selected OOB cases are exactly the transparent dispatch/data cases in the
definition. -/
theorem selectedOob_cases
    {N : Nat} {s : State}
    (h : selectedOob N s) :
    dispatchCase N s = .fetchOutOfBounds ∨
      (dispatchCase N s = .handler .lb ∧
        lbRegistersValid s = true ∧
        inDomain N (lbDataAddr s) = false) ∨
      (dispatchCase N s = .handler .sb ∧
        sbRegistersValid s = true ∧
        inDomain N (sbDataAddr s) = false) :=
  h

/-- Bounded handler dispatch is reached only after successful instruction fetch. -/
theorem fetchInDomain_of_dispatchCase_handler
    {N : Nat} {s : State} {kind : Concrete.HandlerKind}
    (hDispatch : dispatchCase N s = .handler kind) :
    fetchInDomain N s.pc = true := by
  cases s with
  | mk status pc regs mem =>
      cases status <;> simp [dispatchCase] at hDispatch
      by_cases hAlign : Programmable.pcAligned pc = true
      · simp [hAlign] at hDispatch
        by_cases hFetch : fetchInDomain N pc = true
        · exact hFetch
        · simp [hFetch] at hDispatch
      · simp [hAlign] at hDispatch

/-- Required-address side-condition hook for handler fetches.

The domain hypothesis is intentionally accepted for the 2.10 side-condition
pattern, although bounded handler dispatch already implies fetch success. -/
theorem requiredAddresses_handler_fetch
    {N : Nat} {s : State} {kind : Concrete.HandlerKind}
    (hDispatch : dispatchCase N s = .handler kind)
    (_hReq : addressesInDomain N (requiredAddresses N s)) :
    fetchInDomain N s.pc = true :=
  fetchInDomain_of_dispatchCase_handler hDispatch

/-- Generic data-address side-condition hook for ordinary handlers. -/
theorem requiredAddresses_handler_data
    {N : Nat} {s : State} {kind : Concrete.HandlerKind} {addr : Programmable.Addr}
    (hDispatch : dispatchCase N s = .handler kind)
    (hReq : addressesInDomain N (requiredAddresses N s))
    (hAddr : requiredDataAddr? kind s = some addr) :
    Domain N addr := by
  apply hReq addr
  simp [requiredAddresses, hDispatch, requiredAddressesForHandler, hAddr]

/-- LB handler side-condition hook for its valid-register data address. -/
theorem requiredAddresses_lb_data
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .handler .lb)
    (hRegs : lbRegistersValid s = true)
    (hReq : addressesInDomain N (requiredAddresses N s)) :
    Domain N (lbDataAddr s) :=
  requiredAddresses_handler_data hDispatch hReq (requiredDataAddr?_lb_valid s hRegs)

/-- SB handler side-condition hook for its valid-register data address. -/
theorem requiredAddresses_sb_data
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .handler .sb)
    (hRegs : sbRegistersValid s = true)
    (hReq : addressesInDomain N (requiredAddresses N s)) :
    Domain N (sbDataAddr s) :=
  requiredAddresses_handler_data hDispatch hReq (requiredDataAddr?_sb_valid s hRegs)

/-- Every selected OOB case makes the priority-sensitive required-address list
fail the domain predicate. -/
theorem selectedOob_not_requiredAddressesInDomain
    {N : Nat} {s : State}
    (hSelected : selectedOob N s) :
    ¬ addressesInDomain N (requiredAddresses N s) := by
  intro hReq
  rcases hSelected with hFetch | hLb | hSb
  · have hShape := requiredAddresses_fetchOutOfBounds (N := N) (s := s) hFetch
    have hFetchTrue := fetchInDomain_of_requiredAddresses_eq_fetch hShape hReq
    have hFetchFalse := fetchInDomain_false_of_dispatchCase_fetchOutOfBounds hFetch
    simp [hFetchTrue] at hFetchFalse
  · rcases hLb with ⟨hDispatch, hRegs, hData⟩
    have hDomain : Domain N (lbDataAddr s) :=
      requiredAddresses_lb_data hDispatch hRegs hReq
    have hDataTrue : inDomain N (lbDataAddr s) = true :=
      (inDomain_iff N (lbDataAddr s)).2 hDomain
    simp [hDataTrue] at hData
  · rcases hSb with ⟨hDispatch, hRegs, hData⟩
    have hDomain : Domain N (sbDataAddr s) :=
      requiredAddresses_sb_data hDispatch hRegs hReq
    have hDataTrue : inDomain N (sbDataAddr s) = true :=
      (inDomain_iff N (sbDataAddr s)).2 hDomain
    simp [hDataTrue] at hData

/-! ## Pre-dispatch bounded/concrete compatibility -/

@[simp] theorem terminalStatus_ofProgrammable (status : Programmable.Status) :
    terminalStatus (Status.ofProgrammable status) = Concrete.terminalStatus status := by
  cases status with
  | running => rfl
  | halted => rfl
  | stuck reason => cases reason <;> rfl

@[simp] theorem terminal_ofConcrete (s : Concrete.State) :
    terminal (ofConcrete s) = Concrete.terminal s := by
  cases s
  simp [terminal, Concrete.terminal]

@[simp] theorem opByte_ofConcrete (s : Concrete.State) :
    opByte (ofConcrete s) = Concrete.opByte s := rfl

@[simp] theorem fieldA_ofConcrete (s : Concrete.State) :
    fieldA (ofConcrete s) = Concrete.fieldA s := rfl

@[simp] theorem fieldB_ofConcrete (s : Concrete.State) :
    fieldB (ofConcrete s) = Concrete.fieldB s := rfl

@[simp] theorem fieldC_ofConcrete (s : Concrete.State) :
    fieldC (ofConcrete s) = Concrete.fieldC s := rfl

@[simp] theorem addiRegistersValid_ofConcrete (s : Concrete.State) :
    addiRegistersValid (ofConcrete s) = Concrete.addiRegistersValid s := rfl

@[simp] theorem lbRegistersValid_ofConcrete (s : Concrete.State) :
    lbRegistersValid (ofConcrete s) = Concrete.lbRegistersValid s := rfl

@[simp] theorem sbRegistersValid_ofConcrete (s : Concrete.State) :
    sbRegistersValid (ofConcrete s) = Concrete.sbRegistersValid s := rfl

@[simp] theorem addRegistersValid_ofConcrete (s : Concrete.State) :
    addRegistersValid (ofConcrete s) = Concrete.addRegistersValid s := rfl

@[simp] theorem mulRegistersValid_ofConcrete (s : Concrete.State) :
    mulRegistersValid (ofConcrete s) = Concrete.mulRegistersValid s := rfl

@[simp] theorem beqRegistersValid_ofConcrete (s : Concrete.State) :
    beqRegistersValid (ofConcrete s) = Concrete.beqRegistersValid s := rfl

@[simp] theorem lbDataAddr_ofConcrete (s : Concrete.State) :
    lbDataAddr (ofConcrete s) = Programmable.lbAddr s.regs s.mem s.pc := rfl

@[simp] theorem sbDataAddr_ofConcrete (s : Concrete.State) :
    sbDataAddr (ofConcrete s) = Programmable.sbAddr s.regs s.mem s.pc := rfl

@[simp] theorem haltedState_ofConcrete (s : Concrete.State) :
    haltedState (ofConcrete s) = ofConcrete (Concrete.haltedState s) := by
  cases s
  rfl

@[simp] theorem stuckState_ofConcrete
    (s : Concrete.State) (reason : Programmable.StuckReason) :
    stuckState (ofConcrete s) (StuckReason.ofProgrammable reason) =
      ofConcrete (Concrete.stuckState s reason) := by
  cases s
  cases reason <;> rfl

/-- Injected concrete states preserve misaligned-pc bounded dispatch. -/
theorem dispatchCase_ofConcrete_misaligned_of_running
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = false) :
    dispatchCase N (ofConcrete s) = .misalignedPc := by
  apply dispatchCase_misaligned_of_running
  · change Status.ofProgrammable s.status = Status.running
    rw [hStatus]
    rfl
  · simpa [ofConcrete] using hAlign

/-- Injected concrete states preserve bounded fetch-OOB dispatch after running
and alignment have been established. -/
theorem dispatchCase_ofConcrete_fetchOutOfBounds_of_running
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = false) :
    dispatchCase N (ofConcrete s) = .fetchOutOfBounds := by
  apply dispatchCase_fetchOutOfBounds_of_running
  · change Status.ofProgrammable s.status = Status.running
    rw [hStatus]
    rfl
  · simpa [ofConcrete] using hAlign
  · simpa [ofConcrete] using hFetch

/-- Injected concrete states preserve invalid-opcode bounded dispatch when the
bounded fetch requirement is satisfied. -/
theorem dispatchCase_ofConcrete_invalidOpcode_of_running
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hValid : Programmable.validOpcodeByte (Concrete.opByte s) = false) :
    dispatchCase N (ofConcrete s) = .invalidOpcode := by
  apply dispatchCase_invalidOpcode_of_running
  · change Status.ofProgrammable s.status = Status.running
    rw [hStatus]
    rfl
  · simpa [ofConcrete] using hAlign
  · simpa [ofConcrete] using hFetch
  · simpa using hValid

/-- Injected concrete states preserve HALT bounded dispatch when the bounded
fetch requirement is satisfied. -/
theorem dispatchCase_ofConcrete_halt_of_running
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.haltOpcode) :
    dispatchCase N (ofConcrete s) = .halt := by
  apply dispatchCase_halt_of_running
  · change Status.ofProgrammable s.status = Status.running
    rw [hStatus]
    rfl
  · simpa [ofConcrete] using hAlign
  · simpa [ofConcrete] using hFetch
  · simpa using hOp

/-- Injected concrete states preserve ADDI handler dispatch when the bounded
fetch requirement is satisfied. -/
theorem dispatchCase_ofConcrete_addi_of_running
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.addiOpcode) :
    dispatchCase N (ofConcrete s) = .handler .addi := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      have hOp' : Programmable.opByte mem pc = Programmable.addiOpcode := by
        simpa [Concrete.opByte] using hOp
      simp [dispatchCase, ofConcrete, Status.ofProgrammable, opByte, hAlign, hFetch, hOp',
        Concrete.handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.addiOpcode]

/-- Injected concrete states preserve ADD handler dispatch when the bounded
fetch requirement is satisfied. -/
theorem dispatchCase_ofConcrete_add_of_running
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.addOpcode) :
    dispatchCase N (ofConcrete s) = .handler .add := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      have hOp' : Programmable.opByte mem pc = Programmable.addOpcode := by
        simpa [Concrete.opByte] using hOp
      simp [dispatchCase, ofConcrete, Status.ofProgrammable, opByte, hAlign, hFetch, hOp',
        Concrete.handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.addOpcode]

/-- Injected concrete states preserve LB handler dispatch when the bounded
fetch requirement is satisfied. -/
theorem dispatchCase_ofConcrete_lb_of_running
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.lbOpcode) :
    dispatchCase N (ofConcrete s) = .handler .lb := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      have hOp' : Programmable.opByte mem pc = Programmable.lbOpcode := by
        simpa [Concrete.opByte] using hOp
      simp [dispatchCase, ofConcrete, Status.ofProgrammable, opByte, hAlign, hFetch, hOp',
        Concrete.handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.lbOpcode]

/-- Injected concrete states preserve SB handler dispatch when the bounded
fetch requirement is satisfied. -/
theorem dispatchCase_ofConcrete_sb_of_running
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.sbOpcode) :
    dispatchCase N (ofConcrete s) = .handler .sb := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      have hOp' : Programmable.opByte mem pc = Programmable.sbOpcode := by
        simpa [Concrete.opByte] using hOp
      simp [dispatchCase, ofConcrete, Status.ofProgrammable, opByte, hAlign, hFetch, hOp',
        Concrete.handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.sbOpcode]

/-- Injected concrete states preserve BEQ handler dispatch when the bounded
fetch requirement is satisfied. This premise set intentionally contains no
domain check for the branch target. -/
theorem dispatchCase_ofConcrete_beq_of_running
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.beqOpcode) :
    dispatchCase N (ofConcrete s) = .handler .beq := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      have hOp' : Programmable.opByte mem pc = Programmable.beqOpcode := by
        simpa [Concrete.opByte] using hOp
      simp [dispatchCase, ofConcrete, Status.ofProgrammable, opByte, hAlign, hFetch, hOp',
        Concrete.handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.beqOpcode]

/-- Injected concrete states preserve GOTO handler dispatch when the bounded
fetch requirement is satisfied. The branch target is not checked in the current
bounded step. -/
theorem dispatchCase_ofConcrete_goto_of_running
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.gotoOpcode) :
    dispatchCase N (ofConcrete s) = .handler .goto := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      have hOp' : Programmable.opByte mem pc = Programmable.gotoOpcode := by
        simpa [Concrete.opByte] using hOp
      simp [dispatchCase, ofConcrete, Status.ofProgrammable, opByte, hAlign, hFetch, hOp',
        Concrete.handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.gotoOpcode]




/-- Injected concrete states preserve SLLI handler dispatch when the bounded
fetch requirement is satisfied. -/
theorem dispatchCase_ofConcrete_slli_of_running
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.slliOpcode) :
    dispatchCase N (ofConcrete s) = .handler .slli := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      have hOp' : Programmable.opByte mem pc = Programmable.slliOpcode := by
        simpa [Concrete.opByte] using hOp
      simp [dispatchCase, ofConcrete, Status.ofProgrammable, opByte, hAlign, hFetch, hOp',
        Concrete.handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.slliOpcode]

/-- Injected concrete states preserve SRLI handler dispatch when the bounded
fetch requirement is satisfied. -/
theorem dispatchCase_ofConcrete_srli_of_running
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.srliOpcode) :
    dispatchCase N (ofConcrete s) = .handler .srli := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      have hOp' : Programmable.opByte mem pc = Programmable.srliOpcode := by
        simpa [Concrete.opByte] using hOp
      simp [dispatchCase, ofConcrete, Status.ofProgrammable, opByte, hAlign, hFetch, hOp',
        Concrete.handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.srliOpcode]

/-- Injected concrete states preserve SRAI handler dispatch when the bounded
fetch requirement is satisfied. -/
theorem dispatchCase_ofConcrete_srai_of_running
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.sraiOpcode) :
    dispatchCase N (ofConcrete s) = .handler .srai := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      have hOp' : Programmable.opByte mem pc = Programmable.sraiOpcode := by
        simpa [Concrete.opByte] using hOp
      simp [dispatchCase, ofConcrete, Status.ofProgrammable, opByte, hAlign, hFetch, hOp',
        Concrete.handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.sraiOpcode]

/-- Injected concrete states preserve MUL handler dispatch when the bounded
fetch requirement is satisfied. -/
theorem dispatchCase_ofConcrete_mul_of_running
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.mulOpcode) :
    dispatchCase N (ofConcrete s) = .handler .mul := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      have hOp' : Programmable.opByte mem pc = Programmable.mulOpcode := by
        simpa [Concrete.opByte] using hOp
      simp [dispatchCase, ofConcrete, Status.ofProgrammable, opByte, hAlign, hFetch, hOp',
        Concrete.handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.mulOpcode]

/-! ## LB handler -/

/-- Identity ordinary handlers for bounded pre-dispatch examples and tests only. -/
def identityHandlers : HandlerFamily where
  addi := id
  add := id
  lb := id
  sb := id
  beq := id
  goto := id
  slli := id
  srli := id
  srai := id
  mul := id

/-- Bounded LB handler.

Register-field validity has priority over data-domain checks. Only valid-register
LB states compute and check the data address for bounded memory membership. -/
def lbHandler (N : Nat) (s : State) : State :=
  if lbRegistersValid s then
    if inDomain N (lbDataAddr s) then
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.lbRegs s.regs s.mem s.pc
        mem := s.mem }
    else
      stuckState s .outOfBounds
  else
    stuckState s .invalidRegister

/-- Install the bounded LB handler for domain size `N` into an existing handler family. -/
def withLbHandler (N : Nat) (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with lb := lbHandler N }

@[simp] theorem withLbHandler_apply_lb (N : Nat) (handlers : HandlerFamily) (s : State) :
    (withLbHandler N handlers).apply .lb s = lbHandler N s := rfl

/-- Valid-register, in-domain LB has the same architectural update shape as the
unbounded concrete LB handler. -/
theorem lbHandler_valid_inDomain
    (N : Nat) (s : State)
    (hRegs : lbRegistersValid s = true)
    (hData : inDomain N (lbDataAddr s) = true) :
    lbHandler N s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.lbRegs s.regs s.mem s.pc
        mem := s.mem } := by
  simp [lbHandler, hRegs, hData]

/-- Invalid LB register fields get stuck before any data-domain check. -/
theorem lbHandler_invalidRegister
    (N : Nat) (s : State)
    (hRegs : lbRegistersValid s = false) :
    lbHandler N s = stuckState s .invalidRegister := by
  simp [lbHandler, hRegs]

/-- Valid-register LB with out-of-domain data address gets stuck out-of-bounds. -/
theorem lbHandler_dataOutOfBounds
    (N : Nat) (s : State)
    (hRegs : lbRegistersValid s = true)
    (hData : inDomain N (lbDataAddr s) = false) :
    lbHandler N s = stuckState s .outOfBounds := by
  simp [lbHandler, hRegs, hData]

theorem lbHandler_valid_inDomain_status
    (N : Nat) (s : State)
    (hRegs : lbRegistersValid s = true)
    (hData : inDomain N (lbDataAddr s) = true) :
    (lbHandler N s).status = .running := by
  simp [lbHandler_valid_inDomain, hRegs, hData]

theorem lbHandler_valid_inDomain_pc
    (N : Nat) (s : State)
    (hRegs : lbRegistersValid s = true)
    (hData : inDomain N (lbDataAddr s) = true) :
    (lbHandler N s).pc = Programmable.fallthroughPc s.pc := by
  simp [lbHandler_valid_inDomain, hRegs, hData]

theorem lbHandler_valid_inDomain_regs
    (N : Nat) (s : State)
    (hRegs : lbRegistersValid s = true)
    (hData : inDomain N (lbDataAddr s) = true) :
    (lbHandler N s).regs = Programmable.lbRegs s.regs s.mem s.pc := by
  simp [lbHandler_valid_inDomain, hRegs, hData]

theorem lbHandler_valid_inDomain_mem
    (N : Nat) (s : State)
    (hRegs : lbRegistersValid s = true)
    (hData : inDomain N (lbDataAddr s) = true) :
    (lbHandler N s).mem = s.mem := by
  simp [lbHandler_valid_inDomain, hRegs, hData]

theorem lbHandler_invalidRegister_status
    (N : Nat) (s : State)
    (hRegs : lbRegistersValid s = false) :
    (lbHandler N s).status = .stuck .invalidRegister := by
  simp [lbHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem lbHandler_invalidRegister_pc
    (N : Nat) (s : State)
    (hRegs : lbRegistersValid s = false) :
    (lbHandler N s).pc = s.pc := by
  simp [lbHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem lbHandler_invalidRegister_regs
    (N : Nat) (s : State)
    (hRegs : lbRegistersValid s = false) :
    (lbHandler N s).regs = s.regs := by
  simp [lbHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem lbHandler_invalidRegister_mem
    (N : Nat) (s : State)
    (hRegs : lbRegistersValid s = false) :
    (lbHandler N s).mem = s.mem := by
  simp [lbHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem lbHandler_dataOutOfBounds_status
    (N : Nat) (s : State)
    (hRegs : lbRegistersValid s = true)
    (hData : inDomain N (lbDataAddr s) = false) :
    (lbHandler N s).status = .stuck .outOfBounds := by
  simp [lbHandler_dataOutOfBounds, hRegs, hData, stuckState, withStatus]

theorem lbHandler_dataOutOfBounds_pc
    (N : Nat) (s : State)
    (hRegs : lbRegistersValid s = true)
    (hData : inDomain N (lbDataAddr s) = false) :
    (lbHandler N s).pc = s.pc := by
  simp [lbHandler_dataOutOfBounds, hRegs, hData, stuckState, withStatus]

theorem lbHandler_dataOutOfBounds_regs
    (N : Nat) (s : State)
    (hRegs : lbRegistersValid s = true)
    (hData : inDomain N (lbDataAddr s) = false) :
    (lbHandler N s).regs = s.regs := by
  simp [lbHandler_dataOutOfBounds, hRegs, hData, stuckState, withStatus]

theorem lbHandler_dataOutOfBounds_mem
    (N : Nat) (s : State)
    (hRegs : lbRegistersValid s = true)
    (hData : inDomain N (lbDataAddr s) = false) :
    (lbHandler N s).mem = s.mem := by
  simp [lbHandler_dataOutOfBounds, hRegs, hData, stuckState, withStatus]

/-- Required-address side conditions imply the valid LB update shape. -/
theorem lbHandler_valid_of_required
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .handler .lb)
    (hRegs : lbRegistersValid s = true)
    (hReq : addressesInDomain N (requiredAddresses N s)) :
    lbHandler N s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.lbRegs s.regs s.mem s.pc
        mem := s.mem } := by
  have hDomain : Domain N (lbDataAddr s) :=
    requiredAddresses_lb_data hDispatch hRegs hReq
  exact lbHandler_valid_inDomain N s hRegs ((inDomain_iff N (lbDataAddr s)).2 hDomain)

/-- Valid-register, in-domain bounded LB agrees with the unbounded concrete LB
handler on injected concrete states. -/
theorem lbHandler_valid_inDomain_ofConcrete
    (N : Nat) (s : Concrete.State)
    (hRegs : Concrete.lbRegistersValid s = true)
    (hData : inDomain N (lbDataAddr (ofConcrete s)) = true) :
    lbHandler N (ofConcrete s) = ofConcrete (Concrete.lbHandler s) := by
  have hBoundRegs : lbRegistersValid (ofConcrete s) = true := by
    simpa using hRegs
  rw [lbHandler_valid_inDomain N (ofConcrete s) hBoundRegs hData]
  simp [Concrete.lbHandler, hRegs, ofConcrete, Status.ofProgrammable]

/-- Invalid-register bounded LB agrees with concrete invalid-register LB and
does not consult the data-domain check. -/
theorem lbHandler_invalidRegister_ofConcrete
    (N : Nat) (s : Concrete.State)
    (hRegs : Concrete.lbRegistersValid s = false) :
    lbHandler N (ofConcrete s) = ofConcrete (Concrete.lbHandler s) := by
  have hBoundRegs : lbRegistersValid (ofConcrete s) = false := by
    simpa using hRegs
  rw [lbHandler_invalidRegister N (ofConcrete s) hBoundRegs]
  simp [Concrete.lbHandler, hRegs, stuckState, Concrete.stuckState, withStatus,
    Concrete.withStatus, ofConcrete, Status.ofProgrammable, StuckReason.ofProgrammable]

/-- Valid-register, out-of-domain LB data address produces the bounded-only
out-of-bounds stuck state. -/
theorem lbHandler_dataOutOfBounds_ofConcrete
    (N : Nat) (s : Concrete.State)
    (hRegs : Concrete.lbRegistersValid s = true)
    (hData : inDomain N (lbDataAddr (ofConcrete s)) = false) :
    lbHandler N (ofConcrete s) = stuckState (ofConcrete s) .outOfBounds := by
  have hBoundRegs : lbRegistersValid (ofConcrete s) = true := by
    simpa using hRegs
  exact lbHandler_dataOutOfBounds N (ofConcrete s) hBoundRegs hData

/-- If bounded pre-dispatch selects LB, the family with LB installed delegates
to `lbHandler N`. -/
theorem stepWithLbHandler
    (N : Nat) (handlers : HandlerFamily) (s : State)
    (h : dispatchCase N s = .handler .lb) :
    stepWithHandlers N (withLbHandler N handlers) s = some (lbHandler N s) := by
  simpa using stepWithHandlers_handler N (withLbHandler N handlers) s .lb h


/-! ## SB handler -/

/-- Bounded SB handler.

Register-field validity has priority over data-domain checks. Only valid-register
SB states compute and check the data address for bounded memory membership. -/
def sbHandler (N : Nat) (s : State) : State :=
  if sbRegistersValid s then
    if inDomain N (sbDataAddr s) then
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := s.regs
        mem := Programmable.sbMem s.regs s.mem s.pc }
    else
      stuckState s .outOfBounds
  else
    stuckState s .invalidRegister

/-- Install the bounded SB handler for domain size `N` into an existing handler family. -/
def withSbHandler (N : Nat) (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with sb := sbHandler N }

@[simp] theorem withSbHandler_apply_sb (N : Nat) (handlers : HandlerFamily) (s : State) :
    (withSbHandler N handlers).apply .sb s = sbHandler N s := rfl

/-- Valid-register, in-domain SB has the same architectural update shape as the
unbounded concrete SB handler. -/
theorem sbHandler_valid_inDomain
    (N : Nat) (s : State)
    (hRegs : sbRegistersValid s = true)
    (hData : inDomain N (sbDataAddr s) = true) :
    sbHandler N s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := s.regs
        mem := Programmable.sbMem s.regs s.mem s.pc } := by
  simp [sbHandler, hRegs, hData]

/-- Invalid SB register fields get stuck before any data-domain check. -/
theorem sbHandler_invalidRegister
    (N : Nat) (s : State)
    (hRegs : sbRegistersValid s = false) :
    sbHandler N s = stuckState s .invalidRegister := by
  simp [sbHandler, hRegs]

/-- Valid-register SB with out-of-domain data address gets stuck out-of-bounds. -/
theorem sbHandler_dataOutOfBounds
    (N : Nat) (s : State)
    (hRegs : sbRegistersValid s = true)
    (hData : inDomain N (sbDataAddr s) = false) :
    sbHandler N s = stuckState s .outOfBounds := by
  simp [sbHandler, hRegs, hData]

theorem sbHandler_valid_inDomain_status
    (N : Nat) (s : State)
    (hRegs : sbRegistersValid s = true)
    (hData : inDomain N (sbDataAddr s) = true) :
    (sbHandler N s).status = .running := by
  simp [sbHandler_valid_inDomain, hRegs, hData]

theorem sbHandler_valid_inDomain_pc
    (N : Nat) (s : State)
    (hRegs : sbRegistersValid s = true)
    (hData : inDomain N (sbDataAddr s) = true) :
    (sbHandler N s).pc = Programmable.fallthroughPc s.pc := by
  simp [sbHandler_valid_inDomain, hRegs, hData]

theorem sbHandler_valid_inDomain_regs
    (N : Nat) (s : State)
    (hRegs : sbRegistersValid s = true)
    (hData : inDomain N (sbDataAddr s) = true) :
    (sbHandler N s).regs = s.regs := by
  simp [sbHandler_valid_inDomain, hRegs, hData]

theorem sbHandler_valid_inDomain_mem
    (N : Nat) (s : State)
    (hRegs : sbRegistersValid s = true)
    (hData : inDomain N (sbDataAddr s) = true) :
    (sbHandler N s).mem = Programmable.sbMem s.regs s.mem s.pc := by
  simp [sbHandler_valid_inDomain, hRegs, hData]

theorem sbHandler_invalidRegister_status
    (N : Nat) (s : State)
    (hRegs : sbRegistersValid s = false) :
    (sbHandler N s).status = .stuck .invalidRegister := by
  simp [sbHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem sbHandler_invalidRegister_pc
    (N : Nat) (s : State)
    (hRegs : sbRegistersValid s = false) :
    (sbHandler N s).pc = s.pc := by
  simp [sbHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem sbHandler_invalidRegister_regs
    (N : Nat) (s : State)
    (hRegs : sbRegistersValid s = false) :
    (sbHandler N s).regs = s.regs := by
  simp [sbHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem sbHandler_invalidRegister_mem
    (N : Nat) (s : State)
    (hRegs : sbRegistersValid s = false) :
    (sbHandler N s).mem = s.mem := by
  simp [sbHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem sbHandler_dataOutOfBounds_status
    (N : Nat) (s : State)
    (hRegs : sbRegistersValid s = true)
    (hData : inDomain N (sbDataAddr s) = false) :
    (sbHandler N s).status = .stuck .outOfBounds := by
  simp [sbHandler_dataOutOfBounds, hRegs, hData, stuckState, withStatus]

theorem sbHandler_dataOutOfBounds_pc
    (N : Nat) (s : State)
    (hRegs : sbRegistersValid s = true)
    (hData : inDomain N (sbDataAddr s) = false) :
    (sbHandler N s).pc = s.pc := by
  simp [sbHandler_dataOutOfBounds, hRegs, hData, stuckState, withStatus]

theorem sbHandler_dataOutOfBounds_regs
    (N : Nat) (s : State)
    (hRegs : sbRegistersValid s = true)
    (hData : inDomain N (sbDataAddr s) = false) :
    (sbHandler N s).regs = s.regs := by
  simp [sbHandler_dataOutOfBounds, hRegs, hData, stuckState, withStatus]

theorem sbHandler_dataOutOfBounds_mem
    (N : Nat) (s : State)
    (hRegs : sbRegistersValid s = true)
    (hData : inDomain N (sbDataAddr s) = false) :
    (sbHandler N s).mem = s.mem := by
  simp [sbHandler_dataOutOfBounds, hRegs, hData, stuckState, withStatus]

/-- Required-address side conditions imply the valid SB update shape. -/
theorem sbHandler_valid_of_required
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .handler .sb)
    (hRegs : sbRegistersValid s = true)
    (hReq : addressesInDomain N (requiredAddresses N s)) :
    sbHandler N s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := s.regs
        mem := Programmable.sbMem s.regs s.mem s.pc } := by
  have hDomain : Domain N (sbDataAddr s) :=
    requiredAddresses_sb_data hDispatch hRegs hReq
  exact sbHandler_valid_inDomain N s hRegs ((inDomain_iff N (sbDataAddr s)).2 hDomain)

/-- Valid-register, in-domain bounded SB agrees with the unbounded concrete SB
handler on injected concrete states. -/
theorem sbHandler_valid_inDomain_ofConcrete
    (N : Nat) (s : Concrete.State)
    (hRegs : Concrete.sbRegistersValid s = true)
    (hData : inDomain N (sbDataAddr (ofConcrete s)) = true) :
    sbHandler N (ofConcrete s) = ofConcrete (Concrete.sbHandler s) := by
  have hBoundRegs : sbRegistersValid (ofConcrete s) = true := by
    simpa using hRegs
  rw [sbHandler_valid_inDomain N (ofConcrete s) hBoundRegs hData]
  simp [Concrete.sbHandler, hRegs, ofConcrete, Status.ofProgrammable]

/-- Invalid-register bounded SB agrees with concrete invalid-register SB and
does not consult the data-domain check. -/
theorem sbHandler_invalidRegister_ofConcrete
    (N : Nat) (s : Concrete.State)
    (hRegs : Concrete.sbRegistersValid s = false) :
    sbHandler N (ofConcrete s) = ofConcrete (Concrete.sbHandler s) := by
  have hBoundRegs : sbRegistersValid (ofConcrete s) = false := by
    simpa using hRegs
  rw [sbHandler_invalidRegister N (ofConcrete s) hBoundRegs]
  simp [Concrete.sbHandler, hRegs, stuckState, Concrete.stuckState, withStatus,
    Concrete.withStatus, ofConcrete, Status.ofProgrammable, StuckReason.ofProgrammable]

/-- Valid-register, out-of-domain SB data address produces the bounded-only
out-of-bounds stuck state. -/
theorem sbHandler_dataOutOfBounds_ofConcrete
    (N : Nat) (s : Concrete.State)
    (hRegs : Concrete.sbRegistersValid s = true)
    (hData : inDomain N (sbDataAddr (ofConcrete s)) = false) :
    sbHandler N (ofConcrete s) = stuckState (ofConcrete s) .outOfBounds := by
  have hBoundRegs : sbRegistersValid (ofConcrete s) = true := by
    simpa using hRegs
  exact sbHandler_dataOutOfBounds N (ofConcrete s) hBoundRegs hData

/-- If bounded pre-dispatch selects SB, the family with SB installed delegates
to `sbHandler N`. -/
theorem stepWithSbHandler
    (N : Nat) (handlers : HandlerFamily) (s : State)
    (h : dispatchCase N s = .handler .sb) :
    stepWithHandlers N (withSbHandler N handlers) s = some (sbHandler N s) := by
  simpa using stepWithHandlers_handler N (withSbHandler N handlers) s .sb h


/-! ## ADDI handler -/

/-- Bounded ADDI handler.

ADDI has no data address, so bounded domain failure for ADDI is entirely a
pre-dispatch fetch concern. The handler only preserves the existing
invalid-register behavior. -/
def addiHandler (s : State) : State :=
  if addiRegistersValid s then
    { status := .running
      pc := Programmable.fallthroughPc s.pc
      regs := Programmable.addiRegs s.regs s.mem s.pc
      mem := s.mem }
  else
    stuckState s .invalidRegister

/-- Install the bounded ADDI handler into an existing handler family. -/
def withAddiHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with addi := addiHandler }

@[simp] theorem withAddiHandler_apply_addi (handlers : HandlerFamily) (s : State) :
    (withAddiHandler handlers).apply .addi s = addiHandler s := rfl

/-- Valid-register ADDI has the same architectural update shape as the
unbounded concrete ADDI handler. -/
theorem addiHandler_valid
    (s : State)
    (hRegs : addiRegistersValid s = true) :
    addiHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.addiRegs s.regs s.mem s.pc
        mem := s.mem } := by
  simp [addiHandler, hRegs]

/-- Invalid ADDI register fields get stuck. -/
theorem addiHandler_invalidRegister
    (s : State)
    (hRegs : addiRegistersValid s = false) :
    addiHandler s = stuckState s .invalidRegister := by
  simp [addiHandler, hRegs]

theorem addiHandler_valid_status
    (s : State)
    (hRegs : addiRegistersValid s = true) :
    (addiHandler s).status = .running := by
  simp [addiHandler_valid, hRegs]

theorem addiHandler_valid_pc
    (s : State)
    (hRegs : addiRegistersValid s = true) :
    (addiHandler s).pc = Programmable.fallthroughPc s.pc := by
  simp [addiHandler_valid, hRegs]

theorem addiHandler_valid_regs
    (s : State)
    (hRegs : addiRegistersValid s = true) :
    (addiHandler s).regs = Programmable.addiRegs s.regs s.mem s.pc := by
  simp [addiHandler_valid, hRegs]

theorem addiHandler_valid_mem
    (s : State)
    (hRegs : addiRegistersValid s = true) :
    (addiHandler s).mem = s.mem := by
  simp [addiHandler_valid, hRegs]

theorem addiHandler_invalidRegister_status
    (s : State)
    (hRegs : addiRegistersValid s = false) :
    (addiHandler s).status = .stuck .invalidRegister := by
  simp [addiHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem addiHandler_invalidRegister_pc
    (s : State)
    (hRegs : addiRegistersValid s = false) :
    (addiHandler s).pc = s.pc := by
  simp [addiHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem addiHandler_invalidRegister_regs
    (s : State)
    (hRegs : addiRegistersValid s = false) :
    (addiHandler s).regs = s.regs := by
  simp [addiHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem addiHandler_invalidRegister_mem
    (s : State)
    (hRegs : addiRegistersValid s = false) :
    (addiHandler s).mem = s.mem := by
  simp [addiHandler_invalidRegister, hRegs, stuckState, withStatus]

/-- Required-address side conditions are accepted for uniform 2.10 shape;
ADDI itself needs only valid register fields once dispatch reaches the handler. -/
theorem addiHandler_valid_of_required
    {N : Nat} {s : State}
    (_hDispatch : dispatchCase N s = .handler .addi)
    (hRegs : addiRegistersValid s = true)
    (_hReq : addressesInDomain N (requiredAddresses N s)) :
    addiHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.addiRegs s.regs s.mem s.pc
        mem := s.mem } :=
  addiHandler_valid s hRegs

/-- Bounded ADDI handler agrees with the unbounded concrete ADDI handler on
injected concrete states. ADDI has no bounded data-domain check. -/
theorem addiHandler_ofConcrete (s : Concrete.State) :
    addiHandler (ofConcrete s) = ofConcrete (Concrete.addiHandler s) := by
  by_cases hRegs : addiRegistersValid (ofConcrete s) = true
  · have hConcreteRegs : Concrete.addiRegistersValid s = true := by
      simpa using hRegs
    rw [addiHandler_valid (ofConcrete s) hRegs]
    simp [Concrete.addiHandler, hConcreteRegs, ofConcrete, Status.ofProgrammable]
  · have hRegsFalse : addiRegistersValid (ofConcrete s) = false := by
      cases h : addiRegistersValid (ofConcrete s) <;> simp_all
    have hConcreteRegsFalse : Concrete.addiRegistersValid s = false := by
      simpa using hRegsFalse
    rw [addiHandler_invalidRegister (ofConcrete s) hRegsFalse]
    simp [Concrete.addiHandler, hConcreteRegsFalse, stuckState, Concrete.stuckState,
      withStatus, Concrete.withStatus, ofConcrete, Status.ofProgrammable,
      StuckReason.ofProgrammable]


/-- If bounded pre-dispatch selects ADDI, the family with ADDI installed delegates
to `addiHandler`. -/
theorem stepWithAddiHandler
    (N : Nat) (handlers : HandlerFamily) (s : State)
    (h : dispatchCase N s = .handler .addi) :
    stepWithHandlers N (withAddiHandler handlers) s = some (addiHandler s) := by
  simpa using stepWithHandlers_handler N (withAddiHandler handlers) s .addi h




/-! ## SLLI handler -/

/-- Bounded SLLI handler.

SLLI has no data address, so bounded domain failure for SLLI is entirely a
pre-dispatch fetch concern. The handler only preserves the existing
invalid-register behavior. -/
def slliHandler (s : State) : State :=
  if slliRegistersValid s then
    { status := .running
      pc := Programmable.fallthroughPc s.pc
      regs := Programmable.slliRegs s.regs s.mem s.pc
      mem := s.mem }
  else
    stuckState s .invalidRegister

/-- Install the bounded SLLI handler into an existing handler family. -/
def withSlliHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with slli := slliHandler }

@[simp] theorem withSlliHandler_apply_slli (handlers : HandlerFamily) (s : State) :
    (withSlliHandler handlers).apply .slli s = slliHandler s := rfl

/-- Valid-register SLLI has the same architectural update shape as the
unbounded concrete SLLI handler. -/
theorem slliHandler_valid
    (s : State)
    (hRegs : slliRegistersValid s = true) :
    slliHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.slliRegs s.regs s.mem s.pc
        mem := s.mem } := by
  simp [slliHandler, hRegs]

/-- Invalid SLLI register fields get stuck. -/
theorem slliHandler_invalidRegister
    (s : State)
    (hRegs : slliRegistersValid s = false) :
    slliHandler s = stuckState s .invalidRegister := by
  simp [slliHandler, hRegs]

/-- Bounded SLLI handler agrees with the unbounded concrete SLLI handler on
injected concrete states. SLLI has no bounded data-domain check. -/
theorem slliHandler_ofConcrete (s : Concrete.State) :
    slliHandler (ofConcrete s) = ofConcrete (Concrete.slliHandler s) := by
  by_cases hRegs : slliRegistersValid (ofConcrete s) = true
  · have hConcreteRegs : Concrete.slliRegistersValid s = true := by
      simpa [slliRegistersValid, Concrete.slliRegistersValid, ofConcrete, fieldA, fieldB, Concrete.fieldA, Concrete.fieldB] using hRegs
    rw [slliHandler_valid (ofConcrete s) hRegs]
    simp [Concrete.slliHandler, hConcreteRegs, ofConcrete, Status.ofProgrammable]
  · have hRegsFalse : slliRegistersValid (ofConcrete s) = false := by
      cases h : slliRegistersValid (ofConcrete s) <;> simp_all
    have hConcreteRegsFalse : Concrete.slliRegistersValid s = false := by
      simpa [slliRegistersValid, Concrete.slliRegistersValid, ofConcrete, fieldA, fieldB, Concrete.fieldA, Concrete.fieldB] using hRegsFalse
    rw [slliHandler_invalidRegister (ofConcrete s) hRegsFalse]
    simp [Concrete.slliHandler, hConcreteRegsFalse, stuckState, Concrete.stuckState,
      withStatus, Concrete.withStatus, ofConcrete, Status.ofProgrammable,
      StuckReason.ofProgrammable]

/-- If bounded pre-dispatch selects SLLI, the family with SLLI installed delegates
to `slliHandler`. -/
theorem stepWithSlliHandler
    (N : Nat) (handlers : HandlerFamily) (s : State)
    (h : dispatchCase N s = .handler .slli) :
    stepWithHandlers N (withSlliHandler handlers) s = some (slliHandler s) := by
  simpa using stepWithHandlers_handler N (withSlliHandler handlers) s .slli h



/-! ## SRLI handler -/

/-- Bounded SRLI handler.

SRLI has no data address, so bounded domain failure for SRLI is entirely a
pre-dispatch fetch concern. The handler only preserves the existing
invalid-register behavior. -/
def srliHandler (s : State) : State :=
  if srliRegistersValid s then
    { status := .running
      pc := Programmable.fallthroughPc s.pc
      regs := Programmable.srliRegs s.regs s.mem s.pc
      mem := s.mem }
  else
    stuckState s .invalidRegister

/-- Install the bounded SRLI handler into an existing handler family. -/
def withSrliHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with srli := srliHandler }

@[simp] theorem withSrliHandler_apply_srli (handlers : HandlerFamily) (s : State) :
    (withSrliHandler handlers).apply .srli s = srliHandler s := rfl

/-- Valid-register SRLI has the same architectural update shape as the
unbounded concrete SRLI handler. -/
theorem srliHandler_valid
    (s : State)
    (hRegs : srliRegistersValid s = true) :
    srliHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.srliRegs s.regs s.mem s.pc
        mem := s.mem } := by
  simp [srliHandler, hRegs]

/-- Invalid SRLI register fields get stuck. -/
theorem srliHandler_invalidRegister
    (s : State)
    (hRegs : srliRegistersValid s = false) :
    srliHandler s = stuckState s .invalidRegister := by
  simp [srliHandler, hRegs]

/-- Bounded SRLI handler agrees with the unbounded concrete SRLI handler on
injected concrete states. SRLI has no bounded data-domain check. -/
theorem srliHandler_ofConcrete (s : Concrete.State) :
    srliHandler (ofConcrete s) = ofConcrete (Concrete.srliHandler s) := by
  by_cases hRegs : srliRegistersValid (ofConcrete s) = true
  · have hConcreteRegs : Concrete.srliRegistersValid s = true := by
      simpa [srliRegistersValid, Concrete.srliRegistersValid, ofConcrete, fieldA, fieldB, Concrete.fieldA, Concrete.fieldB] using hRegs
    rw [srliHandler_valid (ofConcrete s) hRegs]
    simp [Concrete.srliHandler, hConcreteRegs, ofConcrete, Status.ofProgrammable]
  · have hRegsFalse : srliRegistersValid (ofConcrete s) = false := by
      cases h : srliRegistersValid (ofConcrete s) <;> simp_all
    have hConcreteRegsFalse : Concrete.srliRegistersValid s = false := by
      simpa [srliRegistersValid, Concrete.srliRegistersValid, ofConcrete, fieldA, fieldB, Concrete.fieldA, Concrete.fieldB] using hRegsFalse
    rw [srliHandler_invalidRegister (ofConcrete s) hRegsFalse]
    simp [Concrete.srliHandler, hConcreteRegsFalse, stuckState, Concrete.stuckState,
      withStatus, Concrete.withStatus, ofConcrete, Status.ofProgrammable,
      StuckReason.ofProgrammable]

/-- If bounded pre-dispatch selects SRLI, the family with SRLI installed delegates
to `srliHandler`. -/
theorem stepWithSrliHandler
    (N : Nat) (handlers : HandlerFamily) (s : State)
    (h : dispatchCase N s = .handler .srli) :
    stepWithHandlers N (withSrliHandler handlers) s = some (srliHandler s) := by
  simpa using stepWithHandlers_handler N (withSrliHandler handlers) s .srli h



/-! ## SRAI handler -/

/-- Bounded SRAI handler.

SRAI has no data address, so bounded domain failure for SRAI is entirely a
pre-dispatch fetch concern. The handler only preserves the existing
invalid-register behavior. -/
def sraiHandler (s : State) : State :=
  if sraiRegistersValid s then
    { status := .running
      pc := Programmable.fallthroughPc s.pc
      regs := Programmable.sraiRegs s.regs s.mem s.pc
      mem := s.mem }
  else
    stuckState s .invalidRegister

/-- Install the bounded SRAI handler into an existing handler family. -/
def withSraiHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with srai := sraiHandler }

@[simp] theorem withSraiHandler_apply_srai (handlers : HandlerFamily) (s : State) :
    (withSraiHandler handlers).apply .srai s = sraiHandler s := rfl

/-- Valid-register SRAI has the same architectural update shape as the
unbounded concrete SRAI handler. -/
theorem sraiHandler_valid
    (s : State)
    (hRegs : sraiRegistersValid s = true) :
    sraiHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.sraiRegs s.regs s.mem s.pc
        mem := s.mem } := by
  simp [sraiHandler, hRegs]

/-- Invalid SRAI register fields get stuck. -/
theorem sraiHandler_invalidRegister
    (s : State)
    (hRegs : sraiRegistersValid s = false) :
    sraiHandler s = stuckState s .invalidRegister := by
  simp [sraiHandler, hRegs]

/-- Bounded SRAI handler agrees with the unbounded concrete SRAI handler on
injected concrete states. SRAI has no bounded data-domain check. -/
theorem sraiHandler_ofConcrete (s : Concrete.State) :
    sraiHandler (ofConcrete s) = ofConcrete (Concrete.sraiHandler s) := by
  by_cases hRegs : sraiRegistersValid (ofConcrete s) = true
  · have hConcreteRegs : Concrete.sraiRegistersValid s = true := by
      simpa [sraiRegistersValid, Concrete.sraiRegistersValid, ofConcrete, fieldA, fieldB, Concrete.fieldA, Concrete.fieldB] using hRegs
    rw [sraiHandler_valid (ofConcrete s) hRegs]
    simp [Concrete.sraiHandler, hConcreteRegs, ofConcrete, Status.ofProgrammable]
  · have hRegsFalse : sraiRegistersValid (ofConcrete s) = false := by
      cases h : sraiRegistersValid (ofConcrete s) <;> simp_all
    have hConcreteRegsFalse : Concrete.sraiRegistersValid s = false := by
      simpa [sraiRegistersValid, Concrete.sraiRegistersValid, ofConcrete, fieldA, fieldB, Concrete.fieldA, Concrete.fieldB] using hRegsFalse
    rw [sraiHandler_invalidRegister (ofConcrete s) hRegsFalse]
    simp [Concrete.sraiHandler, hConcreteRegsFalse, stuckState, Concrete.stuckState,
      withStatus, Concrete.withStatus, ofConcrete, Status.ofProgrammable,
      StuckReason.ofProgrammable]

/-- If bounded pre-dispatch selects SRAI, the family with SRAI installed delegates
to `sraiHandler`. -/
theorem stepWithSraiHandler
    (N : Nat) (handlers : HandlerFamily) (s : State)
    (h : dispatchCase N s = .handler .srai) :
    stepWithHandlers N (withSraiHandler handlers) s = some (sraiHandler s) := by
  simpa using stepWithHandlers_handler N (withSraiHandler handlers) s .srai h

/-! ## MUL handler -/

/-- Bounded MUL handler. MUL has no bounded data-domain check; only the
pre-dispatch fetch concern exists. -/
def mulHandler (s : State) : State :=
  if mulRegistersValid s then
    { status := .running
      pc := Programmable.fallthroughPc s.pc
      regs := Programmable.mulRegs s.regs s.mem s.pc
      mem := s.mem }
  else
    stuckState s .invalidRegister

/-- Install the bounded MUL handler into an existing handler family. -/
def withMulHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with mul := mulHandler }

@[simp] theorem withMulHandler_apply_mul (handlers : HandlerFamily) (s : State) :
    (withMulHandler handlers).apply .mul s = mulHandler s := rfl

/-- Valid-register MUL has the same architectural update shape as the
unbounded concrete MUL handler. -/
theorem mulHandler_valid
    (s : State)
    (hRegs : mulRegistersValid s = true) :
    mulHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.mulRegs s.regs s.mem s.pc
        mem := s.mem } := by
  simp [mulHandler, hRegs]

/-- Invalid MUL register fields get stuck. -/
theorem mulHandler_invalidRegister
    (s : State)
    (hRegs : mulRegistersValid s = false) :
    mulHandler s = stuckState s .invalidRegister := by
  simp [mulHandler, hRegs]

/-- Bounded MUL handler agrees with the unbounded concrete MUL handler on
injected concrete states. MUL has no bounded data-domain check. -/
theorem mulHandler_ofConcrete (s : Concrete.State) :
    mulHandler (ofConcrete s) = ofConcrete (Concrete.mulHandler s) := by
  by_cases hRegs : mulRegistersValid (ofConcrete s) = true
  · have hConcreteRegs : Concrete.mulRegistersValid s = true := by
      simpa [mulRegistersValid, Concrete.mulRegistersValid, ofConcrete, fieldA, fieldB, fieldC,
        Concrete.fieldA, Concrete.fieldB, Concrete.fieldC] using hRegs
    rw [mulHandler_valid (ofConcrete s) hRegs]
    simp [Concrete.mulHandler, hConcreteRegs, ofConcrete, Status.ofProgrammable]
  · have hRegsFalse : mulRegistersValid (ofConcrete s) = false := by
      cases h : mulRegistersValid (ofConcrete s) <;> simp_all
    have hConcreteRegsFalse : Concrete.mulRegistersValid s = false := by
      simpa [mulRegistersValid, Concrete.mulRegistersValid, ofConcrete, fieldA, fieldB, fieldC,
        Concrete.fieldA, Concrete.fieldB, Concrete.fieldC] using hRegsFalse
    rw [mulHandler_invalidRegister (ofConcrete s) hRegsFalse]
    simp [Concrete.mulHandler, hConcreteRegsFalse, stuckState, Concrete.stuckState,
      withStatus, Concrete.withStatus, ofConcrete, Status.ofProgrammable,
      StuckReason.ofProgrammable]

/-- If bounded pre-dispatch selects MUL, the family with MUL installed delegates
to `mulHandler`. -/
theorem stepWithMulHandler
    (N : Nat) (handlers : HandlerFamily) (s : State)
    (h : dispatchCase N s = .handler .mul) :
    stepWithHandlers N (withMulHandler handlers) s = some (mulHandler s) := by
  simpa using stepWithHandlers_handler N (withMulHandler handlers) s .mul h

/-! ## ADD handler -/

/-- Bounded ADD handler.

ADD has no data address, so bounded domain failure for ADD is entirely a
pre-dispatch fetch concern. The handler only preserves the existing
invalid-register behavior. -/
def addHandler (s : State) : State :=
  if addRegistersValid s then
    { status := .running
      pc := Programmable.fallthroughPc s.pc
      regs := Programmable.addRegs s.regs s.mem s.pc
      mem := s.mem }
  else
    stuckState s .invalidRegister

/-- Install the bounded ADD handler into an existing handler family. -/
def withAddHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with add := addHandler }

@[simp] theorem withAddHandler_apply_add (handlers : HandlerFamily) (s : State) :
    (withAddHandler handlers).apply .add s = addHandler s := rfl

/-- Valid-register ADD has the same architectural update shape as the
unbounded concrete ADD handler. -/
theorem addHandler_valid
    (s : State)
    (hRegs : addRegistersValid s = true) :
    addHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.addRegs s.regs s.mem s.pc
        mem := s.mem } := by
  simp [addHandler, hRegs]

/-- Invalid ADD register fields get stuck. -/
theorem addHandler_invalidRegister
    (s : State)
    (hRegs : addRegistersValid s = false) :
    addHandler s = stuckState s .invalidRegister := by
  simp [addHandler, hRegs]

theorem addHandler_valid_status
    (s : State)
    (hRegs : addRegistersValid s = true) :
    (addHandler s).status = .running := by
  simp [addHandler_valid, hRegs]

theorem addHandler_valid_pc
    (s : State)
    (hRegs : addRegistersValid s = true) :
    (addHandler s).pc = Programmable.fallthroughPc s.pc := by
  simp [addHandler_valid, hRegs]

theorem addHandler_valid_regs
    (s : State)
    (hRegs : addRegistersValid s = true) :
    (addHandler s).regs = Programmable.addRegs s.regs s.mem s.pc := by
  simp [addHandler_valid, hRegs]

theorem addHandler_valid_mem
    (s : State)
    (hRegs : addRegistersValid s = true) :
    (addHandler s).mem = s.mem := by
  simp [addHandler_valid, hRegs]

theorem addHandler_invalidRegister_status
    (s : State)
    (hRegs : addRegistersValid s = false) :
    (addHandler s).status = .stuck .invalidRegister := by
  simp [addHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem addHandler_invalidRegister_pc
    (s : State)
    (hRegs : addRegistersValid s = false) :
    (addHandler s).pc = s.pc := by
  simp [addHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem addHandler_invalidRegister_regs
    (s : State)
    (hRegs : addRegistersValid s = false) :
    (addHandler s).regs = s.regs := by
  simp [addHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem addHandler_invalidRegister_mem
    (s : State)
    (hRegs : addRegistersValid s = false) :
    (addHandler s).mem = s.mem := by
  simp [addHandler_invalidRegister, hRegs, stuckState, withStatus]

/-- Required-address side conditions are accepted for uniform 2.10 shape;
ADD itself needs only valid register fields once dispatch reaches the handler. -/
theorem addHandler_valid_of_required
    {N : Nat} {s : State}
    (_hDispatch : dispatchCase N s = .handler .add)
    (hRegs : addRegistersValid s = true)
    (_hReq : addressesInDomain N (requiredAddresses N s)) :
    addHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.addRegs s.regs s.mem s.pc
        mem := s.mem } :=
  addHandler_valid s hRegs

/-- Bounded ADD handler agrees with the unbounded concrete ADD handler on
injected concrete states. ADD has no bounded data-domain check. -/
theorem addHandler_ofConcrete (s : Concrete.State) :
    addHandler (ofConcrete s) = ofConcrete (Concrete.addHandler s) := by
  by_cases hRegs : addRegistersValid (ofConcrete s) = true
  · have hConcreteRegs : Concrete.addRegistersValid s = true := by
      simpa using hRegs
    rw [addHandler_valid (ofConcrete s) hRegs]
    simp [Concrete.addHandler, hConcreteRegs, ofConcrete, Status.ofProgrammable]
  · have hRegsFalse : addRegistersValid (ofConcrete s) = false := by
      cases h : addRegistersValid (ofConcrete s) <;> simp_all
    have hConcreteRegsFalse : Concrete.addRegistersValid s = false := by
      simpa using hRegsFalse
    rw [addHandler_invalidRegister (ofConcrete s) hRegsFalse]
    simp [Concrete.addHandler, hConcreteRegsFalse, stuckState, Concrete.stuckState,
      withStatus, Concrete.withStatus, ofConcrete, Status.ofProgrammable,
      StuckReason.ofProgrammable]


/-- If bounded pre-dispatch selects ADD, the family with ADD installed delegates
to `addHandler`. -/
theorem stepWithAddHandler
    (N : Nat) (handlers : HandlerFamily) (s : State)
    (h : dispatchCase N s = .handler .add) :
    stepWithHandlers N (withAddHandler handlers) s = some (addHandler s) := by
  simpa using stepWithHandlers_handler N (withAddHandler handlers) s .add h


/-! ## BEQ handler -/

/-- Bounded BEQ handler.

BEQ has no data address and the branch target is not a required address for the
BEQ step. A taken/aligned BEQ may set `pc` outside the bounded domain; the next
bounded pre-dispatch fetch observes that as OOB. -/
def beqHandler (s : State) : State :=
  if beqRegistersValid s then
    if Programmable.beqTaken s.regs s.mem s.pc then
      if Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) then
        { status := .running
          pc := Programmable.beqTarget s.mem s.pc
          regs := s.regs
          mem := s.mem }
      else
        stuckState s .misalignedTarget
    else
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := s.regs
        mem := s.mem }
  else
    stuckState s .invalidRegister

/-- Install the bounded BEQ handler into an existing handler family. -/
def withBeqHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with beq := beqHandler }

@[simp] theorem withBeqHandler_apply_beq (handlers : HandlerFamily) (s : State) :
    (withBeqHandler handlers).apply .beq s = beqHandler s := rfl

/-- Valid-register taken BEQ with aligned target jumps to the target. -/
theorem beqHandler_taken_aligned
    (s : State)
    (hRegs : beqRegistersValid s = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = true)
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = true) :
    beqHandler s =
      { status := .running
        pc := Programmable.beqTarget s.mem s.pc
        regs := s.regs
        mem := s.mem } := by
  simp [beqHandler, hRegs, hTaken, hTarget]

/-- Valid-register taken BEQ with misaligned target gets stuck before update. -/
theorem beqHandler_taken_misalignedTarget
    (s : State)
    (hRegs : beqRegistersValid s = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = true)
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = false) :
    beqHandler s = stuckState s .misalignedTarget := by
  simp [beqHandler, hRegs, hTaken, hTarget]

/-- Valid-register not-taken BEQ falls through without consulting target alignment. -/
theorem beqHandler_not_taken
    (s : State)
    (hRegs : beqRegistersValid s = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = false) :
    beqHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := s.regs
        mem := s.mem } := by
  simp [beqHandler, hRegs, hTaken]

/-- Invalid BEQ register fields get stuck. -/
theorem beqHandler_invalidRegister
    (s : State)
    (hRegs : beqRegistersValid s = false) :
    beqHandler s = stuckState s .invalidRegister := by
  simp [beqHandler, hRegs]

theorem beqHandler_taken_aligned_status
    (s : State)
    (hRegs : beqRegistersValid s = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = true)
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = true) :
    (beqHandler s).status = .running := by
  simp [beqHandler_taken_aligned, hRegs, hTaken, hTarget]

theorem beqHandler_taken_aligned_pc
    (s : State)
    (hRegs : beqRegistersValid s = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = true)
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = true) :
    (beqHandler s).pc = Programmable.beqTarget s.mem s.pc := by
  simp [beqHandler_taken_aligned, hRegs, hTaken, hTarget]

theorem beqHandler_taken_aligned_regs
    (s : State)
    (hRegs : beqRegistersValid s = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = true)
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = true) :
    (beqHandler s).regs = s.regs := by
  simp [beqHandler_taken_aligned, hRegs, hTaken, hTarget]

theorem beqHandler_taken_aligned_mem
    (s : State)
    (hRegs : beqRegistersValid s = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = true)
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = true) :
    (beqHandler s).mem = s.mem := by
  simp [beqHandler_taken_aligned, hRegs, hTaken, hTarget]

theorem beqHandler_taken_misalignedTarget_status
    (s : State)
    (hRegs : beqRegistersValid s = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = true)
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = false) :
    (beqHandler s).status = .stuck .misalignedTarget := by
  simp [beqHandler_taken_misalignedTarget, hRegs, hTaken, hTarget, stuckState, withStatus]

theorem beqHandler_taken_misalignedTarget_pc
    (s : State)
    (hRegs : beqRegistersValid s = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = true)
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = false) :
    (beqHandler s).pc = s.pc := by
  simp [beqHandler_taken_misalignedTarget, hRegs, hTaken, hTarget, stuckState, withStatus]

theorem beqHandler_taken_misalignedTarget_regs
    (s : State)
    (hRegs : beqRegistersValid s = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = true)
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = false) :
    (beqHandler s).regs = s.regs := by
  simp [beqHandler_taken_misalignedTarget, hRegs, hTaken, hTarget, stuckState, withStatus]

theorem beqHandler_taken_misalignedTarget_mem
    (s : State)
    (hRegs : beqRegistersValid s = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = true)
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = false) :
    (beqHandler s).mem = s.mem := by
  simp [beqHandler_taken_misalignedTarget, hRegs, hTaken, hTarget, stuckState, withStatus]

theorem beqHandler_not_taken_status
    (s : State)
    (hRegs : beqRegistersValid s = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = false) :
    (beqHandler s).status = .running := by
  simp [beqHandler_not_taken, hRegs, hTaken]

theorem beqHandler_not_taken_pc
    (s : State)
    (hRegs : beqRegistersValid s = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = false) :
    (beqHandler s).pc = Programmable.fallthroughPc s.pc := by
  simp [beqHandler_not_taken, hRegs, hTaken]

theorem beqHandler_not_taken_regs
    (s : State)
    (hRegs : beqRegistersValid s = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = false) :
    (beqHandler s).regs = s.regs := by
  simp [beqHandler_not_taken, hRegs, hTaken]

theorem beqHandler_not_taken_mem
    (s : State)
    (hRegs : beqRegistersValid s = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = false) :
    (beqHandler s).mem = s.mem := by
  simp [beqHandler_not_taken, hRegs, hTaken]

theorem beqHandler_invalidRegister_status
    (s : State)
    (hRegs : beqRegistersValid s = false) :
    (beqHandler s).status = .stuck .invalidRegister := by
  simp [beqHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem beqHandler_invalidRegister_pc
    (s : State)
    (hRegs : beqRegistersValid s = false) :
    (beqHandler s).pc = s.pc := by
  simp [beqHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem beqHandler_invalidRegister_regs
    (s : State)
    (hRegs : beqRegistersValid s = false) :
    (beqHandler s).regs = s.regs := by
  simp [beqHandler_invalidRegister, hRegs, stuckState, withStatus]

theorem beqHandler_invalidRegister_mem
    (s : State)
    (hRegs : beqRegistersValid s = false) :
    (beqHandler s).mem = s.mem := by
  simp [beqHandler_invalidRegister, hRegs, stuckState, withStatus]

/-- Required-address side conditions are accepted for uniform 2.10 shape;
BEQ targets are not required addresses. -/
theorem beqHandler_taken_aligned_of_required
    {N : Nat} {s : State}
    (_hDispatch : dispatchCase N s = .handler .beq)
    (hRegs : beqRegistersValid s = true)
    (_hReq : addressesInDomain N (requiredAddresses N s))
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = true)
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = true) :
    beqHandler s =
      { status := .running
        pc := Programmable.beqTarget s.mem s.pc
        regs := s.regs
        mem := s.mem } :=
  beqHandler_taken_aligned s hRegs hTaken hTarget

/-- Required-address side conditions are accepted for uniform 2.10 shape;
taken/misaligned BEQ remains a target-alignment error, not OOB. -/
theorem beqHandler_taken_misalignedTarget_of_required
    {N : Nat} {s : State}
    (_hDispatch : dispatchCase N s = .handler .beq)
    (hRegs : beqRegistersValid s = true)
    (_hReq : addressesInDomain N (requiredAddresses N s))
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = true)
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = false) :
    beqHandler s = stuckState s .misalignedTarget :=
  beqHandler_taken_misalignedTarget s hRegs hTaken hTarget

/-- Required-address side conditions are accepted for uniform 2.10 shape;
not-taken BEQ does not consult target alignment or target domain membership. -/
theorem beqHandler_not_taken_of_required
    {N : Nat} {s : State}
    (_hDispatch : dispatchCase N s = .handler .beq)
    (hRegs : beqRegistersValid s = true)
    (_hReq : addressesInDomain N (requiredAddresses N s))
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = false) :
    beqHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := s.regs
        mem := s.mem } :=
  beqHandler_not_taken s hRegs hTaken

/-- Bounded BEQ handler agrees with the unbounded concrete BEQ handler on
injected concrete states. This theorem is intentionally independent of `N`: BEQ
does not check the branch target against the bounded domain during the BEQ step. -/
theorem beqHandler_ofConcrete (s : Concrete.State) :
    beqHandler (ofConcrete s) = ofConcrete (Concrete.beqHandler s) := by
  by_cases hRegs : beqRegistersValid (ofConcrete s) = true
  · have hConcreteRegs : Concrete.beqRegistersValid s = true := by
      simpa using hRegs
    by_cases hTaken : Programmable.beqTaken s.regs s.mem s.pc = true
    · have hTakenBound :
          Programmable.beqTaken (ofConcrete s).regs (ofConcrete s).mem (ofConcrete s).pc = true := by
        simpa [ofConcrete] using hTaken
      by_cases hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = true
      · have hTargetBound :
            Programmable.pcAligned (Programmable.beqTarget (ofConcrete s).mem (ofConcrete s).pc) = true := by
          simpa [ofConcrete] using hTarget
        rw [beqHandler_taken_aligned (ofConcrete s) hRegs hTakenBound hTargetBound]
        simp [Concrete.beqHandler, hConcreteRegs, hTaken, hTarget, ofConcrete,
          Status.ofProgrammable]
      · have hTargetFalse :
            Programmable.pcAligned (Programmable.beqTarget (ofConcrete s).mem (ofConcrete s).pc) = false := by
          cases h : Programmable.pcAligned (Programmable.beqTarget (ofConcrete s).mem (ofConcrete s).pc) <;>
            simp_all [ofConcrete]
        rw [beqHandler_taken_misalignedTarget (ofConcrete s) hRegs hTakenBound hTargetFalse]
        have hConcreteTargetFalse : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = false := by
          cases h : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) <;> simp_all
        simp [Concrete.beqHandler, hConcreteRegs, hTaken, hConcreteTargetFalse, stuckState,
          Concrete.stuckState, withStatus, Concrete.withStatus, ofConcrete,
          Status.ofProgrammable, StuckReason.ofProgrammable]
    · have hTakenFalse :
          Programmable.beqTaken (ofConcrete s).regs (ofConcrete s).mem (ofConcrete s).pc = false := by
        cases h : Programmable.beqTaken (ofConcrete s).regs (ofConcrete s).mem (ofConcrete s).pc <;>
          simp_all [ofConcrete]
      rw [beqHandler_not_taken (ofConcrete s) hRegs hTakenFalse]
      have hConcreteTakenFalse : Programmable.beqTaken s.regs s.mem s.pc = false := by
        cases h : Programmable.beqTaken s.regs s.mem s.pc <;> simp_all
      simp [Concrete.beqHandler, hConcreteRegs, hConcreteTakenFalse, ofConcrete,
        Status.ofProgrammable]
  · have hRegsFalse : beqRegistersValid (ofConcrete s) = false := by
      cases h : beqRegistersValid (ofConcrete s) <;> simp_all
    have hConcreteRegsFalse : Concrete.beqRegistersValid s = false := by
      simpa using hRegsFalse
    rw [beqHandler_invalidRegister (ofConcrete s) hRegsFalse]
    simp [Concrete.beqHandler, hConcreteRegsFalse, stuckState, Concrete.stuckState,
      withStatus, Concrete.withStatus, ofConcrete, Status.ofProgrammable,
      StuckReason.ofProgrammable]


/-- If bounded pre-dispatch selects BEQ, the family with BEQ installed delegates
to `beqHandler`. -/
theorem stepWithBeqHandler
    (N : Nat) (handlers : HandlerFamily) (s : State)
    (h : dispatchCase N s = .handler .beq) :
    stepWithHandlers N (withBeqHandler handlers) s = some (beqHandler s) := by
  simpa using stepWithHandlers_handler N (withBeqHandler handlers) s .beq h


/-! ## GOTO handler -/

/-- Bounded GOTO handler.

GOTO has no data address and the branch target is not a required address for the
current step. An aligned target outside the bounded domain is observed by the
next pre-dispatch fetch. -/
def gotoHandler (s : State) : State :=
  if Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) then
    { status := .running
      pc := Programmable.gotoTarget s.mem s.pc
      regs := s.regs
      mem := s.mem }
  else
    stuckState s .misalignedTarget

/-- Install the bounded GOTO handler into an existing handler family. -/
def withGotoHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with goto := gotoHandler }

@[simp] theorem withGotoHandler_apply_goto (handlers : HandlerFamily) (s : State) :
    (withGotoHandler handlers).apply .goto s = gotoHandler s := rfl

/-- Aligned-target bounded GOTO jumps to the target. -/
theorem gotoHandler_aligned
    (s : State)
    (hTarget : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) = true) :
    gotoHandler s =
      { status := .running
        pc := Programmable.gotoTarget s.mem s.pc
        regs := s.regs
        mem := s.mem } := by
  simp [gotoHandler, hTarget]

/-- Misaligned-target bounded GOTO gets stuck before update. -/
theorem gotoHandler_misalignedTarget
    (s : State)
    (hTarget : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) = false) :
    gotoHandler s = stuckState s .misalignedTarget := by
  simp [gotoHandler, hTarget]

/-- Bounded GOTO agrees with concrete GOTO on injected concrete states. -/
theorem gotoHandler_ofConcrete (s : Concrete.State) :
    gotoHandler (ofConcrete s) = ofConcrete (Concrete.gotoHandler s) := by
  by_cases hTarget : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) = true
  · have hBoundTarget :
        Programmable.pcAligned (Programmable.gotoTarget (ofConcrete s).mem (ofConcrete s).pc) = true := by
      simpa [ofConcrete] using hTarget
    rw [gotoHandler_aligned (ofConcrete s) hBoundTarget]
    simp [Concrete.gotoHandler, hTarget, ofConcrete, Status.ofProgrammable]
  · have hTargetFalse :
        Programmable.pcAligned (Programmable.gotoTarget (ofConcrete s).mem (ofConcrete s).pc) = false := by
      cases h : Programmable.pcAligned (Programmable.gotoTarget (ofConcrete s).mem (ofConcrete s).pc) <;>
        simp_all [ofConcrete]
    rw [gotoHandler_misalignedTarget (ofConcrete s) hTargetFalse]
    have hConcreteTargetFalse : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) = false := by
      cases h : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) <;> simp_all
    simp [Concrete.gotoHandler, hConcreteTargetFalse, stuckState, Concrete.stuckState,
      withStatus, Concrete.withStatus, ofConcrete, Status.ofProgrammable,
      StuckReason.ofProgrammable]

/-- If bounded pre-dispatch selects GOTO, the family with GOTO installed delegates
to `gotoHandler`. -/
theorem stepWithGotoHandler
    (N : Nat) (handlers : HandlerFamily) (s : State)
    (h : dispatchCase N s = .handler .goto) :
    stepWithHandlers N (withGotoHandler handlers) s = some (gotoHandler s) := by
  simpa using stepWithHandlers_handler N (withGotoHandler handlers) s .goto h


/-! ## Completed handler-family integration -/

/-- Completed bounded ordinary-opcode handler family for domain size `N`.

This is the composition/audit point for Stage 2 commits 2.4-2.8: every
ordinary opcode slot is populated by the reviewed bounded handler for that
opcode, and LB/SB close over the same domain size used by pre-dispatch. -/
def handlers (N : Nat) : HandlerFamily where
  addi := addiHandler
  add := addHandler
  lb := lbHandler N
  sb := sbHandler N
  beq := beqHandler
  goto := gotoHandler
  slli := slliHandler
  srli := srliHandler
  srai := sraiHandler
  mul := mulHandler

/-- The completed handler family is equivalent to layering the reviewed
per-opcode installers over the pre-dispatch identity family. -/
theorem handlers_eq_composed (N : Nat) :
    handlers N =
      withMulHandler
        (withSraiHandler
          (withSrliHandler
            (withSlliHandler
            (withGotoHandler
            (withBeqHandler
              (withAddHandler
                (withAddiHandler
                  (withSbHandler N
                    (withLbHandler N identityHandlers))))))))) := by
  rfl

@[simp] theorem handlers_apply_addi (N : Nat) (s : State) :
    (handlers N).apply .addi s = addiHandler s := rfl

@[simp] theorem handlers_apply_add (N : Nat) (s : State) :
    (handlers N).apply .add s = addHandler s := rfl

@[simp] theorem handlers_apply_lb (N : Nat) (s : State) :
    (handlers N).apply .lb s = lbHandler N s := rfl

@[simp] theorem handlers_apply_sb (N : Nat) (s : State) :
    (handlers N).apply .sb s = sbHandler N s := rfl

@[simp] theorem handlers_apply_beq (N : Nat) (s : State) :
    (handlers N).apply .beq s = beqHandler s := rfl

@[simp] theorem handlers_apply_goto (N : Nat) (s : State) :
    (handlers N).apply .goto s = gotoHandler s := rfl

@[simp] theorem handlers_apply_slli (N : Nat) (s : State) :
    (handlers N).apply .slli s = slliHandler s := rfl

@[simp] theorem handlers_apply_srli (N : Nat) (s : State) :
    (handlers N).apply .srli s = srliHandler s := rfl

@[simp] theorem handlers_apply_srai (N : Nat) (s : State) :
    (handlers N).apply .srai s = sraiHandler s := rfl

@[simp] theorem handlers_apply_mul (N : Nat) (s : State) :
    (handlers N).apply .mul s = mulHandler s := rfl

/-- Final bounded executable step for programmable TinyMemory at domain size `N`.

Stage 2.9 only assembles the reviewed handlers behind the reviewed bounded
pre-dispatch layer. Bounded/unbounded compatibility lands in Stage 2.10. -/
def step (N : Nat) : StepFn := stepWithHandlers N (handlers N)

/-- Public relational view of bounded `step`. -/
abbrev Step (N : Nat) : State → State → Prop := StepOf (step N)

/-- Public terminal/non-step view of bounded `step`. -/
abbrev Terminal (N : Nat) : State → Prop := TerminalOf (step N)

/-- `step` is definitionally the reviewed bounded pre-dispatch step with the
completed handler family installed. -/
theorem step_eq_stepWithHandlers (N : Nat) :
    step N = stepWithHandlers N (handlers N) := rfl

/-- The completed bounded step returns `none` exactly for already-terminal inputs. -/
theorem step_terminal_iff (N : Nat) (s : State) :
    Terminal N s ↔ terminal s = true :=
  stepWithHandlers_terminal_iff N (handlers N) s

/-- Equivalent raw `Option` form of `step_terminal_iff`. -/
theorem step_none_iff_terminal (N : Nat) (s : State) :
    step N s = none ↔ terminal s = true :=
  step_terminal_iff N s

/-- The completed bounded step handles misaligned pcs through `.misalignedPc`. -/
theorem step_misaligned
    (N : Nat) (s : State)
    (h : dispatchCase N s = .misalignedPc) :
    step N s = some (stuckState s .misalignedPc) :=
  stepWithHandlers_misaligned N (handlers N) s h

/-- The completed bounded step handles fetch-domain failure through `.outOfBounds`. -/
theorem step_fetchOutOfBounds
    (N : Nat) (s : State)
    (h : dispatchCase N s = .fetchOutOfBounds) :
    step N s = some (stuckState s .outOfBounds) :=
  stepWithHandlers_fetchOutOfBounds N (handlers N) s h

/-- The completed bounded step handles invalid opcodes through `.invalidOpcode`. -/
theorem step_invalidOpcode
    (N : Nat) (s : State)
    (h : dispatchCase N s = .invalidOpcode) :
    step N s = some (stuckState s .invalidOpcode) :=
  stepWithHandlers_invalidOpcode N (handlers N) s h

/-- The completed bounded step handles HALT through `.halted`. -/
theorem step_halt
    (N : Nat) (s : State)
    (h : dispatchCase N s = .halt) :
    step N s = some (haltedState s) :=
  stepWithHandlers_halt N (handlers N) s h

/-- The completed bounded step delegates ADDI to the reviewed ADDI handler. -/
theorem step_addi
    (N : Nat) (s : State)
    (h : dispatchCase N s = .handler .addi) :
    step N s = some (addiHandler s) := by
  simpa [step] using stepWithHandlers_handler N (handlers N) s .addi h

/-- The completed bounded step delegates ADD to the reviewed ADD handler. -/
theorem step_add
    (N : Nat) (s : State)
    (h : dispatchCase N s = .handler .add) :
    step N s = some (addHandler s) := by
  simpa [step] using stepWithHandlers_handler N (handlers N) s .add h

/-- The completed bounded step delegates LB to the reviewed bounded LB handler. -/
theorem step_lb
    (N : Nat) (s : State)
    (h : dispatchCase N s = .handler .lb) :
    step N s = some (lbHandler N s) := by
  simpa [step] using stepWithHandlers_handler N (handlers N) s .lb h

/-- The completed bounded step delegates SB to the reviewed bounded SB handler. -/
theorem step_sb
    (N : Nat) (s : State)
    (h : dispatchCase N s = .handler .sb) :
    step N s = some (sbHandler N s) := by
  simpa [step] using stepWithHandlers_handler N (handlers N) s .sb h

/-- The completed bounded step delegates BEQ to the reviewed BEQ handler. -/
theorem step_beq
    (N : Nat) (s : State)
    (h : dispatchCase N s = .handler .beq) :
    step N s = some (beqHandler s) := by
  simpa [step] using stepWithHandlers_handler N (handlers N) s .beq h

theorem step_goto
    (N : Nat) (s : State)
    (h : dispatchCase N s = .handler .goto) :
    step N s = some (gotoHandler s) := by
  simpa [step] using stepWithHandlers_handler N (handlers N) s .goto h

/-- The completed bounded step delegates SLLI to the reviewed bounded SLLI handler. -/
theorem step_slli
    (N : Nat) (s : State)
    (h : dispatchCase N s = .handler .slli) :
    step N s = some (slliHandler s) := by
  simpa [step] using stepWithHandlers_handler N (handlers N) s .slli h

/-- The completed bounded step delegates SRLI to the reviewed bounded SRLI handler. -/
theorem step_srli
    (N : Nat) (s : State)
    (h : dispatchCase N s = .handler .srli) :
    step N s = some (srliHandler s) := by
  simpa [step] using stepWithHandlers_handler N (handlers N) s .srli h

/-- The completed bounded step delegates SRAI to the reviewed bounded SRAI handler. -/
theorem step_srai
    (N : Nat) (s : State)
    (h : dispatchCase N s = .handler .srai) :
    step N s = some (sraiHandler s) := by
  simpa [step] using stepWithHandlers_handler N (handlers N) s .srai h

/-- The completed bounded step delegates MUL to the reviewed bounded MUL handler. -/
theorem step_mul
    (N : Nat) (s : State)
    (h : dispatchCase N s = .handler .mul) :
    step N s = some (mulHandler s) := by
  simpa [step] using stepWithHandlers_handler N (handlers N) s .mul h


/-- Bounded and concrete injected states agree on terminal/non-step behavior. -/
theorem step_none_iff_concrete_none (N : Nat) (s : Concrete.State) :
    step N (ofConcrete s) = none ↔ Concrete.step s = none := by
  rw [step_none_iff_terminal, Concrete.step_none_iff_terminal, terminal_ofConcrete]

/-- Misaligned-pc pre-dispatch behavior agrees between bounded and concrete
steps on injected concrete states. -/
theorem step_misaligned_agrees_with_concrete
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = false) :
    step N (ofConcrete s) = Option.map ofConcrete (Concrete.step s) := by
  have hBound := dispatchCase_ofConcrete_misaligned_of_running N s hStatus hAlign
  have hConcrete := Concrete.dispatchCase_misalignedPc_of_running s hStatus hAlign
  have hStepBound := step_misaligned N (ofConcrete s) hBound
  have hStepConcrete := Concrete.step_misaligned s hConcrete
  rw [hStepBound, hStepConcrete]
  cases s
  rfl

/-- If bounded fetch fails after running/alignment, bounded steps to the
bounded-only out-of-bounds stuck state. This is intentionally not an agreement
theorem: concrete has no finite-domain fetch failure at this layer. -/
theorem step_fetchOutOfBounds_ofConcrete
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = false) :
    step N (ofConcrete s) = some (stuckState (ofConcrete s) .outOfBounds) := by
  exact step_fetchOutOfBounds N (ofConcrete s)
    (dispatchCase_ofConcrete_fetchOutOfBounds_of_running N s hStatus hAlign hFetch)

/-- Invalid-opcode pre-dispatch behavior agrees between bounded and concrete
steps when the bounded fetch requirement is satisfied. -/
theorem step_invalidOpcode_agrees_with_concrete_when_fetchInDomain
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hValid : Programmable.validOpcodeByte (Concrete.opByte s) = false) :
    step N (ofConcrete s) = Option.map ofConcrete (Concrete.step s) := by
  have hBound := dispatchCase_ofConcrete_invalidOpcode_of_running N s hStatus hAlign hFetch hValid
  have hConcrete := Concrete.dispatchCase_invalidOpcode_of_running s hStatus hAlign hValid
  have hStepBound := step_invalidOpcode N (ofConcrete s) hBound
  have hStepConcrete := Concrete.step_invalidOpcode s hConcrete
  rw [hStepBound, hStepConcrete]
  cases s
  rfl

/-- HALT pre-dispatch behavior agrees between bounded and concrete steps when
the bounded fetch requirement is satisfied. -/
theorem step_halt_agrees_with_concrete_when_fetchInDomain
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.haltOpcode) :
    step N (ofConcrete s) = Option.map ofConcrete (Concrete.step s) := by
  have hBound := dispatchCase_ofConcrete_halt_of_running N s hStatus hAlign hFetch hOp
  have hConcrete := Concrete.dispatchCase_halt_of_running s hStatus hAlign hOp
  have hStepBound := step_halt N (ofConcrete s) hBound
  have hStepConcrete := Concrete.step_halt s hConcrete
  simp [hStepBound, hStepConcrete]

/-- ADDI handler-step behavior agrees between bounded and concrete when the
bounded fetch requirement is satisfied. -/
theorem step_addi_agrees_with_concrete_when_fetchInDomain
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.addiOpcode) :
    step N (ofConcrete s) = Option.map ofConcrete (Concrete.step s) := by
  have hBound := dispatchCase_ofConcrete_addi_of_running N s hStatus hAlign hFetch hOp
  have hConcrete := Concrete.dispatchCase_handler_addi_of_running s hStatus hAlign hOp
  have hStepBound := step_addi N (ofConcrete s) hBound
  have hStepConcrete := Concrete.step_addi s hConcrete
  simp [hStepBound, hStepConcrete, addiHandler_ofConcrete]

/-- ADD handler-step behavior agrees between bounded and concrete when the
bounded fetch requirement is satisfied. -/
theorem step_add_agrees_with_concrete_when_fetchInDomain
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.addOpcode) :
    step N (ofConcrete s) = Option.map ofConcrete (Concrete.step s) := by
  have hBound := dispatchCase_ofConcrete_add_of_running N s hStatus hAlign hFetch hOp
  have hConcrete := Concrete.dispatchCase_handler_add_of_running s hStatus hAlign hOp
  have hStepBound := step_add N (ofConcrete s) hBound
  have hStepConcrete := Concrete.step_add s hConcrete
  simp [hStepBound, hStepConcrete, addHandler_ofConcrete]

/-- Valid-register, in-domain LB handler-step behavior agrees between bounded
and concrete when the bounded fetch and LB data requirements are satisfied. -/
theorem step_lb_agrees_with_concrete_when_dataInDomain
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.lbOpcode)
    (hRegs : Concrete.lbRegistersValid s = true)
    (hData : inDomain N (lbDataAddr (ofConcrete s)) = true) :
    step N (ofConcrete s) = Option.map ofConcrete (Concrete.step s) := by
  have hBound := dispatchCase_ofConcrete_lb_of_running N s hStatus hAlign hFetch hOp
  have hConcrete := Concrete.dispatchCase_handler_lb_of_running s hStatus hAlign hOp
  have hStepBound := step_lb N (ofConcrete s) hBound
  have hStepConcrete := Concrete.step_lb s hConcrete
  simp [hStepBound, hStepConcrete, lbHandler_valid_inDomain_ofConcrete N s hRegs hData]

/-- Invalid-register LB handler-step behavior agrees between bounded and
concrete, and invalid-register priority avoids any data-domain premise. -/
theorem step_lb_invalidRegister_agrees_with_concrete_when_fetchInDomain
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.lbOpcode)
    (hRegs : Concrete.lbRegistersValid s = false) :
    step N (ofConcrete s) = Option.map ofConcrete (Concrete.step s) := by
  have hBound := dispatchCase_ofConcrete_lb_of_running N s hStatus hAlign hFetch hOp
  have hConcrete := Concrete.dispatchCase_handler_lb_of_running s hStatus hAlign hOp
  have hStepBound := step_lb N (ofConcrete s) hBound
  have hStepConcrete := Concrete.step_lb s hConcrete
  simp [hStepBound, hStepConcrete, lbHandler_invalidRegister_ofConcrete N s hRegs]

/-- Valid-register LB with out-of-domain data address traps with the bounded-only
out-of-bounds reason. This is intentionally not an agreement theorem: concrete
has no bounded data-domain failure. -/
theorem step_lb_dataOutOfBounds_ofConcrete
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.lbOpcode)
    (hRegs : Concrete.lbRegistersValid s = true)
    (hData : inDomain N (lbDataAddr (ofConcrete s)) = false) :
    step N (ofConcrete s) = some (stuckState (ofConcrete s) .outOfBounds) := by
  have hBound := dispatchCase_ofConcrete_lb_of_running N s hStatus hAlign hFetch hOp
  have hStepBound := step_lb N (ofConcrete s) hBound
  rw [hStepBound]
  exact congrArg some (lbHandler_dataOutOfBounds_ofConcrete N s hRegs hData)

/-- Valid-register, in-domain SB handler-step behavior agrees between bounded
and concrete when the bounded fetch and SB data requirements are satisfied. -/
theorem step_sb_agrees_with_concrete_when_dataInDomain
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.sbOpcode)
    (hRegs : Concrete.sbRegistersValid s = true)
    (hData : inDomain N (sbDataAddr (ofConcrete s)) = true) :
    step N (ofConcrete s) = Option.map ofConcrete (Concrete.step s) := by
  have hBound := dispatchCase_ofConcrete_sb_of_running N s hStatus hAlign hFetch hOp
  have hConcrete := Concrete.dispatchCase_handler_sb_of_running s hStatus hAlign hOp
  have hStepBound := step_sb N (ofConcrete s) hBound
  have hStepConcrete := Concrete.step_sb s hConcrete
  simp [hStepBound, hStepConcrete, sbHandler_valid_inDomain_ofConcrete N s hRegs hData]

/-- Invalid-register SB handler-step behavior agrees between bounded and
concrete, and invalid-register priority avoids any data-domain premise. -/
theorem step_sb_invalidRegister_agrees_with_concrete_when_fetchInDomain
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.sbOpcode)
    (hRegs : Concrete.sbRegistersValid s = false) :
    step N (ofConcrete s) = Option.map ofConcrete (Concrete.step s) := by
  have hBound := dispatchCase_ofConcrete_sb_of_running N s hStatus hAlign hFetch hOp
  have hConcrete := Concrete.dispatchCase_handler_sb_of_running s hStatus hAlign hOp
  have hStepBound := step_sb N (ofConcrete s) hBound
  have hStepConcrete := Concrete.step_sb s hConcrete
  simp [hStepBound, hStepConcrete, sbHandler_invalidRegister_ofConcrete N s hRegs]

/-- Valid-register SB with out-of-domain data address traps with the bounded-only
out-of-bounds reason. This is intentionally not an agreement theorem: concrete
has no bounded data-domain failure. -/
theorem step_sb_dataOutOfBounds_ofConcrete
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.sbOpcode)
    (hRegs : Concrete.sbRegistersValid s = true)
    (hData : inDomain N (sbDataAddr (ofConcrete s)) = false) :
    step N (ofConcrete s) = some (stuckState (ofConcrete s) .outOfBounds) := by
  have hBound := dispatchCase_ofConcrete_sb_of_running N s hStatus hAlign hFetch hOp
  have hStepBound := step_sb N (ofConcrete s) hBound
  rw [hStepBound]
  exact congrArg some (sbHandler_dataOutOfBounds_ofConcrete N s hRegs hData)

/-- BEQ handler-step behavior agrees between bounded and concrete when the
bounded fetch requirement is satisfied. This theorem intentionally has no branch
target-domain premise; target OOB is observed only by a later fetch. -/
theorem step_beq_agrees_with_concrete_when_fetchInDomain
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.beqOpcode) :
    step N (ofConcrete s) = Option.map ofConcrete (Concrete.step s) := by
  have hBound := dispatchCase_ofConcrete_beq_of_running N s hStatus hAlign hFetch hOp
  have hConcrete := Concrete.dispatchCase_handler_beq_of_running s hStatus hAlign hOp
  have hStepBound := step_beq N (ofConcrete s) hBound
  have hStepConcrete := Concrete.step_beq s hConcrete
  simp [hStepBound, hStepConcrete, beqHandler_ofConcrete]

/-- GOTO handler-step behavior agrees between bounded and concrete when the
bounded fetch requirement is satisfied. The target address is not a current-step
domain requirement. -/
theorem step_goto_agrees_with_concrete_when_fetchInDomain
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.gotoOpcode) :
    step N (ofConcrete s) = Option.map ofConcrete (Concrete.step s) := by
  have hBound := dispatchCase_ofConcrete_goto_of_running N s hStatus hAlign hFetch hOp
  have hConcrete := Concrete.dispatchCase_handler_goto_of_running s hStatus hAlign hOp
  have hStepBound := step_goto N (ofConcrete s) hBound
  have hStepConcrete := Concrete.step_goto s hConcrete
  simp [hStepBound, hStepConcrete, gotoHandler_ofConcrete]

/-- SLLI handler-step behavior agrees between bounded and concrete when the
bounded fetch requirement is satisfied. -/
theorem step_slli_agrees_with_concrete_when_fetchInDomain
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.slliOpcode) :
    step N (ofConcrete s) = Option.map ofConcrete (Concrete.step s) := by
  have hBound := dispatchCase_ofConcrete_slli_of_running N s hStatus hAlign hFetch hOp
  have hConcrete := Concrete.dispatchCase_handler_slli_of_running s hStatus hAlign hOp
  have hStepBound := step_slli N (ofConcrete s) hBound
  have hStepConcrete := Concrete.step_slli s hConcrete
  simp [hStepBound, hStepConcrete, slliHandler_ofConcrete]

/-- SRLI handler-step behavior agrees between bounded and concrete when the
bounded fetch requirement is satisfied. -/
theorem step_srli_agrees_with_concrete_when_fetchInDomain
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.srliOpcode) :
    step N (ofConcrete s) = Option.map ofConcrete (Concrete.step s) := by
  have hBound := dispatchCase_ofConcrete_srli_of_running N s hStatus hAlign hFetch hOp
  have hConcrete := Concrete.dispatchCase_handler_srli_of_running s hStatus hAlign hOp
  have hStepBound := step_srli N (ofConcrete s) hBound
  have hStepConcrete := Concrete.step_srli s hConcrete
  simp [hStepBound, hStepConcrete, srliHandler_ofConcrete]

/-- SRAI handler-step behavior agrees between bounded and concrete when the
bounded fetch requirement is satisfied. -/
theorem step_srai_agrees_with_concrete_when_fetchInDomain
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.sraiOpcode) :
    step N (ofConcrete s) = Option.map ofConcrete (Concrete.step s) := by
  have hBound := dispatchCase_ofConcrete_srai_of_running N s hStatus hAlign hFetch hOp
  have hConcrete := Concrete.dispatchCase_handler_srai_of_running s hStatus hAlign hOp
  have hStepBound := step_srai N (ofConcrete s) hBound
  have hStepConcrete := Concrete.step_srai s hConcrete
  simp [hStepBound, hStepConcrete, sraiHandler_ofConcrete]


/-- MUL handler-step behavior agrees between bounded and concrete when the
bounded fetch requirement is satisfied. -/
theorem step_mul_agrees_with_concrete_when_fetchInDomain
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hOp : Concrete.opByte s = Programmable.mulOpcode) :
    step N (ofConcrete s) = Option.map ofConcrete (Concrete.step s) := by
  have hBound := dispatchCase_ofConcrete_mul_of_running N s hStatus hAlign hFetch hOp
  have hConcrete := Concrete.dispatchCase_handler_mul_of_running s hStatus hAlign hOp
  have hStepBound := step_mul N (ofConcrete s) hBound
  have hStepConcrete := Concrete.step_mul s hConcrete
  simp [hStepBound, hStepConcrete, mulHandler_ofConcrete]

/-! ## One-step bounded/concrete compatibility package -/

/-- Valid non-HALT opcodes are covered by the concrete ordinary-handler table. -/
theorem concrete_handlerKind_complete
    (op : Programmable.Byte)
    (hValid : Programmable.validOpcodeByte op = true)
    (hNotHalt : op ≠ Programmable.haltOpcode) :
    ∃ kind, Concrete.handlerKindOfOpcode? op = some kind :=
  Concrete.handlerKindOfOpcode_complete op hValid hNotHalt

/-- Concrete misaligned dispatch facts, packaged for 2.10g assembly. -/
theorem concrete_dispatchCase_misalignedPc_facts
    {s : Concrete.State}
    (h : Concrete.dispatchCase s = .misalignedPc) :
    s.status = .running ∧ Programmable.pcAligned s.pc = false := by
  cases s with
  | mk status pc regs mem =>
      cases status <;> simp [Concrete.dispatchCase] at h ⊢
      by_cases hAlign : Programmable.pcAligned pc = true
      · simp [hAlign] at h
        by_cases hValid : Programmable.validOpcodeByte
            (Concrete.opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : Concrete.State)) = true
        · simp [hValid] at h
          by_cases hHalt : Concrete.opByte
              ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : Concrete.State) =
              Programmable.haltOpcode
          · simp [hHalt] at h
          · rcases concrete_handlerKind_complete _ hValid hHalt with ⟨kind, hKind⟩
            simp [hHalt, hKind] at h
        · simp [hValid] at h
      · have hAlignFalse : Programmable.pcAligned pc = false := by
          cases hv : Programmable.pcAligned pc <;> simp_all
        exact hAlignFalse

/-- Concrete invalid-opcode dispatch facts, packaged for 2.10g assembly. -/
theorem concrete_dispatchCase_invalidOpcode_facts
    {s : Concrete.State}
    (h : Concrete.dispatchCase s = .invalidOpcode) :
    s.status = .running ∧ Programmable.pcAligned s.pc = true ∧
      Programmable.validOpcodeByte (Concrete.opByte s) = false := by
  cases s with
  | mk status pc regs mem =>
      cases status with
      | running =>
          unfold Concrete.dispatchCase at h
          by_cases hAlign : Programmable.pcAligned pc = true
          · simp [hAlign] at h
            by_cases hValid : Programmable.validOpcodeByte
                (Concrete.opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : Concrete.State)) = true
            · simp [hValid] at h
              by_cases hHalt : Concrete.opByte
                  ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : Concrete.State) =
                  Programmable.haltOpcode
              · simp [hHalt] at h
              · cases hKind : Concrete.handlerKindOfOpcode?
                  (Concrete.opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : Concrete.State)) with
                | none =>
                    rcases concrete_handlerKind_complete _ hValid hHalt with ⟨kind, hKindSome⟩
                    simp [hKind] at hKindSome
                | some kind => simp [hHalt, hKind] at h
            · have hValidFalse : Programmable.validOpcodeByte
                  (Concrete.opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : Concrete.State)) = false := by
                cases hv : Programmable.validOpcodeByte
                    (Concrete.opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : Concrete.State)) <;>
                  simp_all
              exact ⟨rfl, hAlign, hValidFalse⟩
          · simp [hAlign] at h
      | halted => simp [Concrete.dispatchCase] at h
      | stuck reason => simp [Concrete.dispatchCase] at h

/-- Concrete HALT dispatch facts, packaged for 2.10g assembly. -/
theorem concrete_dispatchCase_halt_facts
    {s : Concrete.State}
    (h : Concrete.dispatchCase s = .halt) :
    s.status = .running ∧ Programmable.pcAligned s.pc = true ∧
      Concrete.opByte s = Programmable.haltOpcode := by
  cases s with
  | mk status pc regs mem =>
      cases status with
      | running =>
          unfold Concrete.dispatchCase at h
          by_cases hAlign : Programmable.pcAligned pc = true
          · simp [hAlign] at h
            by_cases hValid : Programmable.validOpcodeByte
                (Concrete.opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : Concrete.State)) = true
            · simp [hValid] at h
              by_cases hHalt : Concrete.opByte
                  ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : Concrete.State) =
                  Programmable.haltOpcode
              · simp [hHalt] at h
                exact ⟨rfl, hAlign, hHalt⟩
              · cases hKind : Concrete.handlerKindOfOpcode?
                    (Concrete.opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : Concrete.State)) <;>
                  simp [hHalt, hKind] at h
            · simp [hValid] at h
          · simp [hAlign] at h
      | halted => simp [Concrete.dispatchCase] at h
      | stuck reason => simp [Concrete.dispatchCase] at h

/-- Required-address agreement hypotheses rule out bounded fetch OOB for an
aligned running injected concrete state. -/
theorem fetchInDomain_of_requiredAddresses_ofConcrete
    (N : Nat) (s : Concrete.State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hReq : addressesInDomain N (requiredAddresses N (ofConcrete s))) :
    fetchInDomain N s.pc = true := by
  by_cases hFetch : fetchInDomain N s.pc = true
  · exact hFetch
  · have hFetchFalse : fetchInDomain N s.pc = false := by
      cases h : fetchInDomain N s.pc <;> simp_all
    have hDispatch := dispatchCase_ofConcrete_fetchOutOfBounds_of_running N s hStatus hAlign hFetchFalse
    have hSelected : selectedOob N (ofConcrete s) := selectedOob_fetch hDispatch
    exact False.elim ((selectedOob_not_requiredAddressesInDomain hSelected) hReq)

/-- Wrapper form used by 2.11 induction: if every address required by the
bounded step is in-domain, a concrete step is mirrored exactly by the bounded
step on the injected state. -/
theorem step_agrees_with_concrete_option_when_required_in_domain
    (N : Nat) (s : Concrete.State)
    (hReq : addressesInDomain N (requiredAddresses N (ofConcrete s))) :
    step N (ofConcrete s) = Option.map ofConcrete (Concrete.step s) := by
  generalize hcase : Concrete.dispatchCase s = c
  cases c with
  | terminal =>
      have hTerm : Concrete.terminal s = true := (Concrete.dispatchCase_terminal_iff s).1 hcase
      have hConcreteNone : Concrete.step s = none := (Concrete.step_none_iff_terminal s).2 hTerm
      have hBoundNone : step N (ofConcrete s) = none := (step_none_iff_concrete_none N s).2 hConcreteNone
      simp [hConcreteNone, hBoundNone]
  | misalignedPc =>
      rcases concrete_dispatchCase_misalignedPc_facts hcase with ⟨hStatus, hAlign⟩
      exact step_misaligned_agrees_with_concrete N s hStatus hAlign
  | invalidOpcode =>
      rcases concrete_dispatchCase_invalidOpcode_facts hcase with ⟨hStatus, hAlign, hValid⟩
      have hFetch := fetchInDomain_of_requiredAddresses_ofConcrete N s hStatus hAlign hReq
      exact step_invalidOpcode_agrees_with_concrete_when_fetchInDomain N s hStatus hAlign hFetch hValid
  | halt =>
      rcases concrete_dispatchCase_halt_facts hcase with ⟨hStatus, hAlign, hOp⟩
      have hFetch := fetchInDomain_of_requiredAddresses_ofConcrete N s hStatus hAlign hReq
      exact step_halt_agrees_with_concrete_when_fetchInDomain N s hStatus hAlign hFetch hOp
  | handler kind =>
      have hEntry := Concrete.dispatchCase_handler_entry hcase
      rcases hEntry with ⟨hStatus, hAlign, _hValid, _hNotHalt, hKind⟩
      have hFetch := fetchInDomain_of_requiredAddresses_ofConcrete N s hStatus hAlign hReq
      cases kind with
      | addi =>
          have hOp := Concrete.handlerKindOfOpcode_addi hKind
          exact step_addi_agrees_with_concrete_when_fetchInDomain N s hStatus hAlign hFetch hOp
      | add =>
          have hOp := Concrete.handlerKindOfOpcode_add hKind
          exact step_add_agrees_with_concrete_when_fetchInDomain N s hStatus hAlign hFetch hOp
      | lb =>
          have hOp := Concrete.handlerKindOfOpcode_lb hKind
          by_cases hRegs : Concrete.lbRegistersValid s = true
          · have hBound := dispatchCase_ofConcrete_lb_of_running N s hStatus hAlign hFetch hOp
            have hBoundRegs : lbRegistersValid (ofConcrete s) = true := by
              simpa using hRegs
            have hDomain : Domain N (lbDataAddr (ofConcrete s)) :=
              requiredAddresses_lb_data hBound hBoundRegs hReq
            have hData : inDomain N (lbDataAddr (ofConcrete s)) = true :=
              (inDomain_iff N (lbDataAddr (ofConcrete s))).2 hDomain
            exact step_lb_agrees_with_concrete_when_dataInDomain N s hStatus hAlign hFetch hOp hRegs hData
          · have hRegsFalse : Concrete.lbRegistersValid s = false := by
              cases h : Concrete.lbRegistersValid s <;> simp_all
            exact step_lb_invalidRegister_agrees_with_concrete_when_fetchInDomain N s hStatus hAlign hFetch hOp hRegsFalse
      | sb =>
          have hOp := Concrete.handlerKindOfOpcode_sb hKind
          by_cases hRegs : Concrete.sbRegistersValid s = true
          · have hBound := dispatchCase_ofConcrete_sb_of_running N s hStatus hAlign hFetch hOp
            have hBoundRegs : sbRegistersValid (ofConcrete s) = true := by
              simpa using hRegs
            have hDomain : Domain N (sbDataAddr (ofConcrete s)) :=
              requiredAddresses_sb_data hBound hBoundRegs hReq
            have hData : inDomain N (sbDataAddr (ofConcrete s)) = true :=
              (inDomain_iff N (sbDataAddr (ofConcrete s))).2 hDomain
            exact step_sb_agrees_with_concrete_when_dataInDomain N s hStatus hAlign hFetch hOp hRegs hData
          · have hRegsFalse : Concrete.sbRegistersValid s = false := by
              cases h : Concrete.sbRegistersValid s <;> simp_all
            exact step_sb_invalidRegister_agrees_with_concrete_when_fetchInDomain N s hStatus hAlign hFetch hOp hRegsFalse
      | beq =>
          have hOp := Concrete.handlerKindOfOpcode_beq hKind
          exact step_beq_agrees_with_concrete_when_fetchInDomain N s hStatus hAlign hFetch hOp
      | goto =>
          have hOp := Concrete.handlerKindOfOpcode_goto hKind
          exact step_goto_agrees_with_concrete_when_fetchInDomain N s hStatus hAlign hFetch hOp
      | slli =>
          have hOp := Concrete.handlerKindOfOpcode_slli hKind
          exact step_slli_agrees_with_concrete_when_fetchInDomain N s hStatus hAlign hFetch hOp
      | srli =>
          have hOp := Concrete.handlerKindOfOpcode_srli hKind
          exact step_srli_agrees_with_concrete_when_fetchInDomain N s hStatus hAlign hFetch hOp
      | srai =>
          have hOp := Concrete.handlerKindOfOpcode_srai hKind
          exact step_srai_agrees_with_concrete_when_fetchInDomain N s hStatus hAlign hFetch hOp
      | mul =>
          have hOp := Concrete.handlerKindOfOpcode_mul hKind
          exact step_mul_agrees_with_concrete_when_fetchInDomain N s hStatus hAlign hFetch hOp

/-- Required in-domain workhorse in the exact shape used by run induction. -/
theorem step_agrees_with_concrete_when_required_in_domain
    (N : Nat) (s s' : Concrete.State)
    (hStep : Concrete.step s = some s')
    (hReq : addressesInDomain N (requiredAddresses N (ofConcrete s))) :
    step N (ofConcrete s) = some (ofConcrete s') := by
  rw [step_agrees_with_concrete_option_when_required_in_domain N s hReq, hStep]
  rfl

/-- Transparent selected-OOB cases all step to the bounded-only OOB stuck state. -/
theorem step_selectedOob_outOfBounds
    {N : Nat} {s : State}
    (hSelected : selectedOob N s) :
    step N s = some (stuckState s .outOfBounds) := by
  rcases selectedOob_cases hSelected with hFetch | hLb | hSb
  · exact step_fetchOutOfBounds N s hFetch
  · rcases hLb with ⟨hDispatch, hRegs, hData⟩
    have hStep := step_lb N s hDispatch
    rw [hStep]
    exact congrArg some (lbHandler_dataOutOfBounds N s hRegs hData)
  · rcases hSb with ⟨hDispatch, hRegs, hData⟩
    have hStep := step_sb N s hDispatch
    rw [hStep]
    exact congrArg some (sbHandler_dataOutOfBounds N s hRegs hData)

/-- Fetch success discharges the required-fetch-address domain predicate. -/
theorem addressesInDomain_requiredFetchAddrs_of_fetchInDomain
    {N : Nat} {s : State}
    (hFetch : fetchInDomain N s.pc = true) :
    addressesInDomain N (requiredFetchAddrs s) :=
  (requiredFetchAddrs_inDomain_iff N s).2 hFetch

/-- If the selected required-address shape is exactly fetch bytes, fetch success
discharges the full required-address predicate. -/
theorem addressesInDomain_requiredAddresses_eq_fetch
    {N : Nat} {s : State}
    (hShape : requiredAddresses N s = requiredFetchAddrs s)
    (hFetch : fetchInDomain N s.pc = true) :
    addressesInDomain N (requiredAddresses N s) := by
  intro addr hAddr
  exact addressesInDomain_requiredFetchAddrs_of_fetchInDomain hFetch addr
    (by simpa [hShape] using hAddr)

/-- Valid/in-domain LB handler dispatch discharges the full required-address predicate. -/
theorem addressesInDomain_requiredAddresses_lb_valid
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .handler .lb)
    (hRegs : lbRegistersValid s = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hData : inDomain N (lbDataAddr s) = true) :
    addressesInDomain N (requiredAddresses N s) := by
  intro addr hAddr
  have hFetchDomain := addressesInDomain_requiredFetchAddrs_of_fetchInDomain (N := N) (s := s) hFetch
  have hDataDomain : Domain N (lbDataAddr s) :=
    (inDomain_iff N (lbDataAddr s)).1 hData
  simp [requiredAddresses, hDispatch, requiredAddressesForHandler,
    requiredDataAddr?_lb_valid s hRegs] at hAddr
  rcases hAddr with hFetchAddr | hDataAddr
  · exact hFetchDomain addr hFetchAddr
  · subst addr
    exact hDataDomain

/-- Valid/in-domain SB handler dispatch discharges the full required-address predicate. -/
theorem addressesInDomain_requiredAddresses_sb_valid
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .handler .sb)
    (hRegs : sbRegistersValid s = true)
    (hFetch : fetchInDomain N s.pc = true)
    (hData : inDomain N (sbDataAddr s) = true) :
    addressesInDomain N (requiredAddresses N s) := by
  intro addr hAddr
  have hFetchDomain := addressesInDomain_requiredFetchAddrs_of_fetchInDomain (N := N) (s := s) hFetch
  have hDataDomain : Domain N (sbDataAddr s) :=
    (inDomain_iff N (sbDataAddr s)).1 hData
  simp [requiredAddresses, hDispatch, requiredAddressesForHandler,
    requiredDataAddr?_sb_valid s hRegs] at hAddr
  rcases hAddr with hFetchAddr | hDataAddr
  · exact hFetchDomain addr hFetchAddr
  · subst addr
    exact hDataDomain

/-- Invalid-opcode dispatch has already fetched the instruction bytes. -/
theorem fetchInDomain_of_dispatchCase_invalidOpcode
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .invalidOpcode) :
    fetchInDomain N s.pc = true := by
  cases s with
  | mk status pc regs mem =>
      cases status <;> simp [dispatchCase] at hDispatch
      by_cases hAlign : Programmable.pcAligned pc = true
      · simp [hAlign] at hDispatch
        by_cases hFetch : fetchInDomain N pc = true
        · exact hFetch
        · simp [hFetch] at hDispatch
      · simp [hAlign] at hDispatch

/-- HALT dispatch has already fetched the instruction bytes. -/
theorem fetchInDomain_of_dispatchCase_halt
    {N : Nat} {s : State}
    (hDispatch : dispatchCase N s = .halt) :
    fetchInDomain N s.pc = true := by
  cases s with
  | mk status pc regs mem =>
      cases status <;> simp [dispatchCase] at hDispatch
      by_cases hAlign : Programmable.pcAligned pc = true
      · simp [hAlign] at hDispatch
        by_cases hFetch : fetchInDomain N pc = true
        · exact hFetch
        · simp [hFetch] at hDispatch
      · simp [hAlign] at hDispatch

/-- If a bounded `some` step lacks required-address coverage, the step must be
one of the transparent selected-OOB cases. -/
theorem selectedOob_of_step_not_requiredAddressesInDomain
    {N : Nat} {s b' : State}
    (hStep : step N s = some b')
    (hNotReq : ¬ addressesInDomain N (requiredAddresses N s)) :
    selectedOob N s := by
  generalize hcase : dispatchCase N s = c
  cases c with
  | terminal =>
      have hTerm : terminal s = true := (dispatchCase_terminal_iff N s).1 hcase
      have hNone : step N s = none := (step_none_iff_terminal N s).2 hTerm
      rw [hNone] at hStep
      cases hStep
  | misalignedPc =>
      have hReq : addressesInDomain N (requiredAddresses N s) := by
        intro addr hAddr
        simp [requiredAddresses, hcase] at hAddr
      exact False.elim (hNotReq hReq)
  | fetchOutOfBounds =>
      exact selectedOob_fetch hcase
  | invalidOpcode =>
      have hFetch := fetchInDomain_of_dispatchCase_invalidOpcode hcase
      have hReq : addressesInDomain N (requiredAddresses N s) :=
        addressesInDomain_requiredAddresses_eq_fetch
          (requiredAddresses_invalidOpcode (N := N) (s := s) hcase) hFetch
      exact False.elim (hNotReq hReq)
  | halt =>
      have hFetch := fetchInDomain_of_dispatchCase_halt hcase
      have hReq : addressesInDomain N (requiredAddresses N s) :=
        addressesInDomain_requiredAddresses_eq_fetch
          (requiredAddresses_halt (N := N) (s := s) hcase) hFetch
      exact False.elim (hNotReq hReq)
  | handler kind =>
      have hFetch := fetchInDomain_of_dispatchCase_handler hcase
      cases kind with
      | addi =>
          have hReq : addressesInDomain N (requiredAddresses N s) := by
            rw [requiredAddresses_handler hcase, requiredAddressesForHandler_addi_eq_fetch]
            exact addressesInDomain_requiredFetchAddrs_of_fetchInDomain hFetch
          exact False.elim (hNotReq hReq)
      | add =>
          have hReq : addressesInDomain N (requiredAddresses N s) := by
            rw [requiredAddresses_handler hcase, requiredAddressesForHandler_add_eq_fetch]
            exact addressesInDomain_requiredFetchAddrs_of_fetchInDomain hFetch
          exact False.elim (hNotReq hReq)
      | lb =>
          by_cases hRegs : lbRegistersValid s = true
          · by_cases hData : inDomain N (lbDataAddr s) = true
            · have hReq := addressesInDomain_requiredAddresses_lb_valid hcase hRegs hFetch hData
              exact False.elim (hNotReq hReq)
            · have hDataFalse : inDomain N (lbDataAddr s) = false := by
                cases h : inDomain N (lbDataAddr s) <;> simp_all
              exact selectedOob_lb_data hcase hRegs hDataFalse
          · have hRegsFalse : lbRegistersValid s = false := by
              cases h : lbRegistersValid s <;> simp_all
            have hReq : addressesInDomain N (requiredAddresses N s) :=
              addressesInDomain_requiredAddresses_eq_fetch
                (requiredAddresses_lb_invalidRegister hcase hRegsFalse) hFetch
            exact False.elim (hNotReq hReq)
      | sb =>
          by_cases hRegs : sbRegistersValid s = true
          · by_cases hData : inDomain N (sbDataAddr s) = true
            · have hReq := addressesInDomain_requiredAddresses_sb_valid hcase hRegs hFetch hData
              exact False.elim (hNotReq hReq)
            · have hDataFalse : inDomain N (sbDataAddr s) = false := by
                cases h : inDomain N (sbDataAddr s) <;> simp_all
              exact selectedOob_sb_data hcase hRegs hDataFalse
          · have hRegsFalse : sbRegistersValid s = false := by
              cases h : sbRegistersValid s <;> simp_all
            have hReq : addressesInDomain N (requiredAddresses N s) :=
              addressesInDomain_requiredAddresses_eq_fetch
                (requiredAddresses_sb_invalidRegister hcase hRegsFalse) hFetch
            exact False.elim (hNotReq hReq)
      | beq =>
          have hReq : addressesInDomain N (requiredAddresses N s) := by
            rw [requiredAddresses_beq hcase]
            exact addressesInDomain_requiredFetchAddrs_of_fetchInDomain hFetch
          exact False.elim (hNotReq hReq)
      | goto =>
          have hReq : addressesInDomain N (requiredAddresses N s) := by
            rw [requiredAddresses_handler hcase, requiredAddressesForHandler_goto_eq_fetch]
            exact addressesInDomain_requiredFetchAddrs_of_fetchInDomain hFetch
          exact False.elim (hNotReq hReq)
      | slli =>
          have hReq : addressesInDomain N (requiredAddresses N s) := by
            rw [requiredAddresses_handler hcase, requiredAddressesForHandler_slli_eq_fetch]
            exact addressesInDomain_requiredFetchAddrs_of_fetchInDomain hFetch
          exact False.elim (hNotReq hReq)
      | srli =>
          have hReq : addressesInDomain N (requiredAddresses N s) := by
            rw [requiredAddresses_handler hcase, requiredAddressesForHandler_srli_eq_fetch]
            exact addressesInDomain_requiredFetchAddrs_of_fetchInDomain hFetch
          exact False.elim (hNotReq hReq)
      | srai =>
          have hReq : addressesInDomain N (requiredAddresses N s) := by
            rw [requiredAddresses_handler hcase, requiredAddressesForHandler_srai_eq_fetch]
            exact addressesInDomain_requiredFetchAddrs_of_fetchInDomain hFetch
          exact False.elim (hNotReq hReq)
      | mul =>
          have hReq : addressesInDomain N (requiredAddresses N s) := by
            rw [requiredAddresses_handler hcase, requiredAddressesForHandler_mul_eq_fetch]
            exact addressesInDomain_requiredFetchAddrs_of_fetchInDomain hFetch
          exact False.elim (hNotReq hReq)

/-- Bundled one-step classification: a bounded step from an injected concrete
state either agrees with a concrete step, or lands in bounded-only OOB. -/
theorem step_compatible_with_concrete
    (N : Nat) (s : Concrete.State) (b' : State)
    (h : step N (ofConcrete s) = some b') :
      (∃ s', Concrete.step s = some s' ∧ b' = ofConcrete s') ∨
      b'.status = .stuck .outOfBounds := by
  by_cases hReq : addressesInDomain N (requiredAddresses N (ofConcrete s))
  · cases hConcrete : Concrete.step s with
    | none =>
        have hBoundNone : step N (ofConcrete s) = none :=
          (step_none_iff_concrete_none N s).2 hConcrete
        rw [hBoundNone] at h
        cases h
    | some s' =>
        left
        refine ⟨s', rfl, ?_⟩
        have hAgree := step_agrees_with_concrete_when_required_in_domain N s s' hConcrete hReq
        rw [hAgree] at h
        exact (Option.some.inj h).symm
  · have hSelected := selectedOob_of_step_not_requiredAddressesInDomain h hReq
    have hOob := step_selectedOob_outOfBounds hSelected
    rw [hOob] at h
    right
    cases h
    simp [stuckState, withStatus]

/-! ## Run functions and concrete-indexed required-address invariant -/

/-- Fuelled bounded execution.

The convention is terminal-stuttering: `runBounded N 0 s = s`; for positive
fuel, a successful step consumes one fuel unit and continues, while `none`
returns the current terminal state. -/
def runBounded (N : Nat) : Nat → State → State
  | 0, s => s
  | fuel + 1, s =>
      match step N s with
      | some s' => runBounded N fuel s'
      | none => s

/-- Fuelled concrete execution with the same terminal-stuttering convention as
`runBounded`. -/
def runConcrete : Nat → Concrete.State → Concrete.State
  | 0, s => s
  | fuel + 1, s =>
      match Concrete.step s with
      | some s' => runConcrete fuel s'
      | none => s

@[simp] theorem runBounded_zero (N : Nat) (s : State) :
    runBounded N 0 s = s := rfl

@[simp] theorem runConcrete_zero (s : Concrete.State) :
    runConcrete 0 s = s := rfl

theorem runBounded_succ_some
    (N fuel : Nat) {s s' : State}
    (hStep : step N s = some s') :
    runBounded N (fuel + 1) s = runBounded N fuel s' := by
  simp [runBounded, hStep]

theorem runBounded_succ_none
    (N fuel : Nat) {s : State}
    (hStep : step N s = none) :
    runBounded N (fuel + 1) s = s := by
  simp [runBounded, hStep]

theorem runConcrete_succ_some
    (fuel : Nat) {s s' : Concrete.State}
    (hStep : Concrete.step s = some s') :
    runConcrete (fuel + 1) s = runConcrete fuel s' := by
  simp [runConcrete, hStep]

theorem runConcrete_succ_none
    (fuel : Nat) {s : Concrete.State}
    (hStep : Concrete.step s = none) :
    runConcrete (fuel + 1) s = s := by
  simp [runConcrete, hStep]

/-- Concrete-indexed invariant for run compatibility.

For each concrete pre-step state before the fuel horizon, if concrete execution
can step, then every address required by the corresponding bounded step on the
injected concrete state is in-domain. If concrete execution is already terminal
(`Concrete.step s = none`), the invariant stops: later terminal stuttering needs
no required-address side condition. -/
def AllRequiredInDomainAlongConcreteRun (N : Nat) : Concrete.State → Nat → Prop
  | _s, 0 => True
  | s, fuel + 1 =>
      match Concrete.step s with
      | none => True
      | some s' =>
          addressesInDomain N (requiredAddresses N (ofConcrete s)) ∧
          AllRequiredInDomainAlongConcreteRun N s' fuel

@[simp] theorem allRequiredInDomainAlongConcreteRun_zero
    (N : Nat) (s : Concrete.State) :
    AllRequiredInDomainAlongConcreteRun N s 0 := by
  simp [AllRequiredInDomainAlongConcreteRun]

theorem allRequiredInDomainAlongConcreteRun_succ_none
    (N fuel : Nat) {s : Concrete.State}
    (hStep : Concrete.step s = none) :
    AllRequiredInDomainAlongConcreteRun N s (fuel + 1) := by
  simp [AllRequiredInDomainAlongConcreteRun, hStep]

theorem allRequiredInDomainAlongConcreteRun_succ_some
    (N fuel : Nat) {s s' : Concrete.State}
    (hStep : Concrete.step s = some s') :
    AllRequiredInDomainAlongConcreteRun N s (fuel + 1) ↔
      addressesInDomain N (requiredAddresses N (ofConcrete s)) ∧
      AllRequiredInDomainAlongConcreteRun N s' fuel := by
  simp [AllRequiredInDomainAlongConcreteRun, hStep]

/-! ## In-domain run compatibility -/

/-- If every concrete pre-step state up to the fuel horizon has all required
bounded addresses in-domain, bounded execution follows concrete execution
exactly for the whole run. -/
theorem run_agrees_with_concrete_when_required_in_domain
    (N : Nat) (s0 : Concrete.State) (k : Nat)
    (hInv : AllRequiredInDomainAlongConcreteRun N s0 k) :
    runBounded N k (ofConcrete s0) = ofConcrete (runConcrete k s0) := by
  induction k generalizing s0 with
  | zero =>
      rfl
  | succ k ih =>
      cases hStep : Concrete.step s0 with
      | none =>
          have hBoundNone : step N (ofConcrete s0) = none :=
            (step_none_iff_concrete_none N s0).2 hStep
          simp [runBounded, runConcrete, hStep, hBoundNone]
      | some s1 =>
          have hParts :=
            (allRequiredInDomainAlongConcreteRun_succ_some N k hStep).1 hInv
          rcases hParts with ⟨hReq, hTail⟩
          have hBoundStep : step N (ofConcrete s0) = some (ofConcrete s1) :=
            step_agrees_with_concrete_when_required_in_domain N s0 s1 hStep hReq
          simp [runBounded, runConcrete, hStep, hBoundStep, ih s1 hTail]

/-! ## First selected-OOB run trap -/

/-- If bounded execution agrees with concrete for `j` steps and the concrete
state at step `j` is a transparent selected-OOB case, then the bounded step at
that boundary traps with bounded-only `.outOfBounds`. -/
theorem run_traps_at_first_required_oob
    (N : Nat) (s0 : Concrete.State) (j : Nat)
    (hPrefix : AllRequiredInDomainAlongConcreteRun N s0 j)
    (hFirstOob : selectedOob N (ofConcrete (runConcrete j s0))) :
    ∃ bTrap,
      runBounded N j (ofConcrete s0) = ofConcrete (runConcrete j s0) ∧
      step N (ofConcrete (runConcrete j s0)) = some bTrap ∧
      bTrap.status = .stuck .outOfBounds := by
  let bTrap := stuckState (ofConcrete (runConcrete j s0)) .outOfBounds
  refine ⟨bTrap, ?_, ?_, ?_⟩
  · exact run_agrees_with_concrete_when_required_in_domain N s0 j hPrefix
  · exact step_selectedOob_outOfBounds hFirstOob
  · simp [bTrap, stuckState, withStatus]
/-! ### Native priority checks for bounded pre-dispatch -/

/-- Minimal bounded state constructor for native checks. -/
def testState (status : Status := .running) (pc : Programmable.Addr := 0#32)
    (regs : Programmable.Regs := Programmable.zeroRegs)
    (mem : Programmable.Mem := Programmable.zeroMem) : State :=
  { status, pc, regs, mem }

/-- Misaligned pc reports `misalignedPc` even when every fetch address is out of domain. -/
example : dispatchCase 0 (testState .running 1#32 Programmable.zeroRegs Programmable.zeroMem) =
    .misalignedPc := by
  native_decide

/-- HALT at the last aligned byte of a bounded domain traps on fetch OOB before decode. -/
example :
    dispatchCase 5 (testState .running 4#32
      Programmable.zeroRegs
      (Programmable.instrMemAt 4#32 Programmable.haltOpcode 0xaa#8 0xbb#8 0xcc#8)) =
      .fetchOutOfBounds := by
  native_decide

/-- Invalid opcode is reported once the complete instruction fetch is in-domain. -/
example : dispatchCase 4 (testState .running 0#32 Programmable.zeroRegs Programmable.invalidOpcodeMem) =
    .invalidOpcode := by
  native_decide

/-- HALT is selected once the complete instruction fetch is in-domain. -/
example : dispatchCase 4 (testState .running 0#32
    Programmable.zeroRegs Programmable.rawHaltWithTrailingBytesMem) =
    .halt := by
  native_decide

/-- Ordinary valid opcode dispatch remains reachable after successful fetch/decode. -/
example : dispatchCase 4 (testState .running 0#32 Programmable.zeroRegs Programmable.addiFortyOneMem) =
    .handler .addi := by
  native_decide

/-! ### Native bounded LB checks -/

example :
    let s := testState .running 0#32 Programmable.regsForLbBase20 Programmable.lbByteFFMem
    Programmable.readReg (lbHandler 21 s).regs 1#3 = 0x000000ff#32 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsForLbBase20 Programmable.lbByteFFMem
    (lbHandler 21 s).pc = 4#32 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsForLbBase20 Programmable.lbByteFFMem
    (lbHandler 21 s).mem 20#32 = 0xff#8 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsForLbBase20 Programmable.lbX0DestinationMem
    Programmable.readReg (lbHandler 21 s).regs Programmable.x0 = 0#32 := by
  native_decide

/-- Valid-register LB with data address outside the bounded domain traps OOB. -/
example :
    let s := testState .running 0#32 Programmable.regsForLbBase20 Programmable.lbByteFFMem
    (lbHandler 20 s).status = .stuck .outOfBounds := by
  native_decide

/-- Invalid-register LB preserves invalid-register priority even when `N = 0`
would make the would-be data address out-of-domain. -/
example :
    let s := testState .running 0#32 Programmable.zeroRegs Programmable.lbInvalidRegisterMem
    (lbHandler 0 s).status = .stuck .invalidRegister := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsForLbBase20 Programmable.lbByteFFMem
    dispatchCase 21 s = .handler .lb := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsForLbBase20 Programmable.lbByteFFMem
    stepWithHandlers 21 (withLbHandler 21 identityHandlers) s = some (lbHandler 21 s) := by
  exact stepWithLbHandler 21 identityHandlers
    (testState .running 0#32 Programmable.regsForLbBase20 Programmable.lbByteFFMem)
    (by native_decide)

/-! ### Native bounded SB checks -/

example :
    let s := testState .running 0#32 Programmable.regsForSbLow8 Programmable.sbLow8StoreMem
    (sbHandler 21 s).mem 20#32 = 0xab#8 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsForSbLow8 Programmable.sbLow8StoreMem
    (sbHandler 21 s).pc = 4#32 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsForSbLow8 Programmable.sbLow8StoreMem
    Programmable.readReg (sbHandler 21 s).regs 1#3 = 0x123456ab#32 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsForSbLow8 Programmable.sbLow8StoreMem
    (sbHandler 21 s).mem 0#32 = Programmable.sbOpcode := by
  native_decide

/-- Valid-register SB with data address outside the bounded domain traps OOB. -/
example :
    let s := testState .running 0#32 Programmable.regsForSbLow8 Programmable.sbLow8StoreMem
    (sbHandler 20 s).status = .stuck .outOfBounds := by
  native_decide

/-- Invalid-register SB preserves invalid-register priority even when `N = 0`
would make the would-be data address out-of-domain. -/
example :
    let s := testState .running 0#32 Programmable.zeroRegs Programmable.sbInvalidRegisterMem
    (sbHandler 0 s).status = .stuck .invalidRegister := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsForSbLow8 Programmable.sbLow8StoreMem
    dispatchCase 21 s = .handler .sb := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsForSbLow8 Programmable.sbLow8StoreMem
    stepWithHandlers 21 (withSbHandler 21 identityHandlers) s = some (sbHandler 21 s) := by
  exact stepWithSbHandler 21 identityHandlers
    (testState .running 0#32 Programmable.regsForSbLow8 Programmable.sbLow8StoreMem)
    (by native_decide)

/-! ### Native bounded ADDI checks -/

example :
    let s := testState .running 0#32 Programmable.zeroRegs Programmable.addiFortyOneMem
    Programmable.readReg (addiHandler s).regs 1#3 = 41#32 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.zeroRegs Programmable.addiFortyOneMem
    (addiHandler s).pc = 4#32 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.zeroRegs Programmable.addiFortyOneMem
    (addiHandler s).mem = s.mem := by
  exact addiHandler_valid_mem
    (testState .running 0#32 Programmable.zeroRegs Programmable.addiFortyOneMem)
    (by native_decide)

example :
    let s := testState .running 0#32 Programmable.zeroRegs Programmable.addiX0DestinationMem
    Programmable.readReg (addiHandler s).regs Programmable.x0 = 0#32 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.zeroRegs Programmable.addiMinusOneMem
    Programmable.readReg (addiHandler s).regs 1#3 = 0xffffffff#32 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsX1One Programmable.addiDecrementMem
    Programmable.readReg (addiHandler s).regs 1#3 = 0#32 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.zeroRegs Programmable.addiInvalidRegisterMem
    (addiHandler s).status = .stuck .invalidRegister := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.zeroRegs Programmable.addiFortyOneMem
    dispatchCase 4 s = .handler .addi := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.zeroRegs Programmable.addiFortyOneMem
    stepWithHandlers 4 (withAddiHandler identityHandlers) s = some (addiHandler s) := by
  exact stepWithAddiHandler 4 identityHandlers
    (testState .running 0#32 Programmable.zeroRegs Programmable.addiFortyOneMem)
    (by native_decide)

/-! ### Native bounded ADD checks -/

example :
    let s := testState .running 0#32 Programmable.regsForAddSimple Programmable.addSimpleMem
    Programmable.readReg (addHandler s).regs 3#3 = 42#32 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsForAddSimple Programmable.addSimpleMem
    (addHandler s).pc = 4#32 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsForAddSimple Programmable.addSimpleMem
    (addHandler s).mem = s.mem := by
  exact addHandler_valid_mem
    (testState .running 0#32 Programmable.regsForAddSimple Programmable.addSimpleMem)
    (by native_decide)

example :
    let s := testState .running 0#32 Programmable.regsForAddSimple Programmable.addX0DestinationMem
    Programmable.readReg (addHandler s).regs Programmable.x0 = 0#32 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsForAddWraparound Programmable.addWraparoundMem
    Programmable.readReg (addHandler s).regs 1#3 = 0#32 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.zeroRegs Programmable.addInvalidRegisterMem
    (addHandler s).status = .stuck .invalidRegister := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsForAddSimple Programmable.addSimpleMem
    dispatchCase 4 s = .handler .add := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsForAddSimple Programmable.addSimpleMem
    stepWithHandlers 4 (withAddHandler identityHandlers) s = some (addHandler s) := by
  exact stepWithAddHandler 4 identityHandlers
    (testState .running 0#32 Programmable.regsForAddSimple Programmable.addSimpleMem)
    (by native_decide)

/-! ### Native bounded BEQ checks -/

example :
    let s := testState .running 0#32 Programmable.regsBeqEqual Programmable.beqTakenMem
    (beqHandler s).pc = 8#32 := by
  native_decide

/-- Taken/aligned BEQ may set pc outside the bounded domain without trapping OOB
in the BEQ step itself. -/
example :
    let s := testState .running 0#32 Programmable.regsBeqEqual Programmable.beqTakenMem
    (beqHandler s).status = .running := by
  native_decide

/-- A taken/aligned target outside the bounded domain is observed by the next
pre-dispatch fetch, not by the BEQ handler. -/
example :
    let s := testState .running 0#32 Programmable.regsBeqEqual Programmable.beqTakenMem
    dispatchCase 4 (beqHandler s) = .fetchOutOfBounds := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsBeqUnequal Programmable.beqMisalignedTargetMem
    (beqHandler s).status = .running := by
  native_decide

/-- Not-taken BEQ falls through even when the encoded target would be misaligned. -/
example :
    let s := testState .running 0#32 Programmable.regsBeqUnequal Programmable.beqMisalignedTargetMem
    (beqHandler s).pc = 4#32 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsBeqEqual Programmable.beqMisalignedTargetMem
    (beqHandler s).status = .stuck .misalignedTarget := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsBeqEqual Programmable.beqMisalignedTargetMem
    (beqHandler s).pc = s.pc := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsBeqEqual Programmable.beqMisalignedTargetMem
    (beqHandler s).regs = s.regs := by
  exact beqHandler_taken_misalignedTarget_regs
    (testState .running 0#32 Programmable.regsBeqEqual Programmable.beqMisalignedTargetMem)
    (by native_decide) (by native_decide) (by native_decide)

example :
    let s := testState .running 0#32 Programmable.regsBeqEqual Programmable.beqMisalignedTargetMem
    (beqHandler s).mem = s.mem := by
  exact beqHandler_taken_misalignedTarget_mem
    (testState .running 0#32 Programmable.regsBeqEqual Programmable.beqMisalignedTargetMem)
    (by native_decide) (by native_decide) (by native_decide)

example :
    let s := testState .running 4#32 Programmable.regsBeqEqual Programmable.beqNegativeOffsetMem
    (beqHandler s).pc = 0#32 := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsBeqEqual Programmable.beqTakenMem
    (beqHandler s).regs = s.regs := by
  exact beqHandler_taken_aligned_regs
    (testState .running 0#32 Programmable.regsBeqEqual Programmable.beqTakenMem)
    (by native_decide) (by native_decide) (by native_decide)

example :
    let s := testState .running 0#32 Programmable.regsBeqEqual Programmable.beqTakenMem
    (beqHandler s).mem = s.mem := by
  exact beqHandler_taken_aligned_mem
    (testState .running 0#32 Programmable.regsBeqEqual Programmable.beqTakenMem)
    (by native_decide) (by native_decide) (by native_decide)

example :
    let s := testState .running 0#32 Programmable.regsBeqUnequal Programmable.beqMisalignedTargetMem
    (beqHandler s).regs = s.regs := by
  exact beqHandler_not_taken_regs
    (testState .running 0#32 Programmable.regsBeqUnequal Programmable.beqMisalignedTargetMem)
    (by native_decide) (by native_decide)

example :
    let s := testState .running 0#32 Programmable.regsBeqUnequal Programmable.beqMisalignedTargetMem
    (beqHandler s).mem = s.mem := by
  exact beqHandler_not_taken_mem
    (testState .running 0#32 Programmable.regsBeqUnequal Programmable.beqMisalignedTargetMem)
    (by native_decide) (by native_decide)

example :
    let s := testState .running 0#32 Programmable.zeroRegs Programmable.beqInvalidRegisterMem
    (beqHandler s).status = .stuck .invalidRegister := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsBeqEqual Programmable.beqTakenMem
    dispatchCase 4 s = .handler .beq := by
  native_decide

example :
    let s := testState .running 0#32 Programmable.regsBeqEqual Programmable.beqTakenMem
    stepWithHandlers 4 (withBeqHandler identityHandlers) s = some (beqHandler s) := by
  exact stepWithBeqHandler 4 identityHandlers
    (testState .running 0#32 Programmable.regsBeqEqual Programmable.beqTakenMem)
    (by native_decide)

/-! ### Native bounded integration checks -/

example :
    let s := testState .running 0#32 Programmable.regsForLbBase20 Programmable.lbByteFFMem
    step 21 s = some (lbHandler 21 s) := by
  exact step_lb 21
    (testState .running 0#32 Programmable.regsForLbBase20 Programmable.lbByteFFMem)
    (by native_decide)

example :
    let s := testState .running 0#32 Programmable.regsForSbLow8 Programmable.sbLow8StoreMem
    step 21 s = some (sbHandler 21 s) := by
  exact step_sb 21
    (testState .running 0#32 Programmable.regsForSbLow8 Programmable.sbLow8StoreMem)
    (by native_decide)

example :
    let s := testState .running 0#32 Programmable.zeroRegs Programmable.addiFortyOneMem
    step 4 s = some (addiHandler s) := by
  exact step_addi 4
    (testState .running 0#32 Programmable.zeroRegs Programmable.addiFortyOneMem)
    (by native_decide)

example :
    let s := testState .running 0#32 Programmable.regsForAddSimple Programmable.addSimpleMem
    step 4 s = some (addHandler s) := by
  exact step_add 4
    (testState .running 0#32 Programmable.regsForAddSimple Programmable.addSimpleMem)
    (by native_decide)

example :
    let s := testState .running 0#32 Programmable.regsBeqEqual Programmable.beqTakenMem
    step 4 s = some (beqHandler s) := by
  exact step_beq 4
    (testState .running 0#32 Programmable.regsBeqEqual Programmable.beqTakenMem)
    (by native_decide)

/-- The final bounded step observes the deferred BEQ target OOB through
pre-dispatch fetch failure at the post-BEQ state. -/
example :
    let s := testState .running 0#32 Programmable.regsBeqEqual Programmable.beqTakenMem
    step 4 (beqHandler s) = some (stuckState (beqHandler s) .outOfBounds) := by
  exact step_fetchOutOfBounds 4
    (beqHandler (testState .running 0#32 Programmable.regsBeqEqual Programmable.beqTakenMem))
    (by native_decide)

example :
    let s := testState .halted 0#32 Programmable.zeroRegs Programmable.zeroMem
    step 4 s = none := by
  exact (step_none_iff_terminal 4
    (testState .halted 0#32 Programmable.zeroRegs Programmable.zeroMem)).2
    (by native_decide)

end Bounded
end Programmable
end TinyMemory
end Examples

end QfAbv
end LTS
end Ghot
