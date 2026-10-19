import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Encoding

/-!
Concrete executable reference substrate for programmable TinyMemory.

Commit 1.1 intentionally does not implement executable step semantics yet. It
freezes the state representation, helper-reuse choice, and the function-derived
relation convention that later commits instantiate with `Concrete.step`.

Representation choice: **Option A** from the reviewed r4 plan. `Concrete.State`
uses the existing `Programmable` `Status`, `Addr`, `Regs`, and `Mem` types
rather than defining parallel state-carrier types. This keeps the concrete layer
anchored to the current `Programmable.C` authority and lets later commits reuse
existing concrete helpers (`readReg`, `writeReg`, `opByte`, `lbRegs`, ...)
without adapter semantics.
-/

namespace Ghot
namespace LTS
namespace QfAbv

open _root_.Ghot.QfAbv

namespace Examples
namespace TinyMemory
namespace Programmable
namespace Concrete

/-- Concrete status is definitionally the authoritative programmable status. -/
abbrev ConcreteStatus := Programmable.Status

/-- Concrete stuck reasons are definitionally the authoritative stuck reasons. -/
abbrev ConcreteStuckReason := Programmable.StuckReason

/-- Concrete state for the unbounded executable reference.

The fields deliberately reuse the authoritative programmable carrier types. This
is the Commit 1.1 helper-reuse decision: no duplicate register or memory model is
introduced at the concrete-reference boundary. -/
structure State where
  status : Programmable.Status
  pc : Programmable.Addr
  regs : Programmable.Regs
  mem : Programmable.Mem

/-- Convert a concrete state to the current symbolic-transition-system config. -/
def toConfig (s : State) : Config Programmable.Status Programmable.Γ :=
  Programmable.configAt s.status s.pc s.regs s.mem

/-- Decode a config over the programmable context back into a concrete state. -/
def ofConfig (cfg : Config Programmable.Status Programmable.Γ) : State :=
  { status := cfg.control
    pc := Env.lookup cfg.env Programmable.pcVar
    regs := Env.lookup cfg.env Programmable.regsVar
    mem := Env.lookup cfg.env Programmable.memVar }

@[simp] theorem toConfig_control (s : State) :
    (toConfig s).control = s.status := rfl

@[simp] theorem toConfig_pc (s : State) :
    Env.lookup (toConfig s).env Programmable.pcVar = s.pc := rfl

@[simp] theorem toConfig_regs (s : State) :
    Env.lookup (toConfig s).env Programmable.regsVar = s.regs := rfl

@[simp] theorem toConfig_mem (s : State) :
    Env.lookup (toConfig s).env Programmable.memVar = s.mem := rfl

@[simp] theorem ofConfig_toConfig (s : State) :
    ofConfig (toConfig s) = s := by
  cases s
  rfl

@[simp] theorem toConfig_ofConfig (cfg : Config Programmable.Status Programmable.Γ) :
    toConfig (ofConfig cfg) = cfg := by
  cases cfg with
  | mk control env =>
      cases env with
      | cons pc rest =>
          cases rest with
          | cons regs rest =>
              cases rest with
              | cons mem rest =>
                  cases rest
                  rfl

/-- Concrete-to-config conversion is injective. -/
theorem toConfig_injective {s t : State} (h : toConfig s = toConfig t) : s = t := by
  have h' := congrArg ofConfig h
  simpa using h'

/-- Executable-step function shape fixed before dispatch semantics is added. -/
abbrev StepFn := State → Option State

/-- Relational view derived from an executable step function. -/
def StepOf (step : StepFn) (s t : State) : Prop :=
  step s = some t

/-- Terminal view derived from an executable step function. -/
def TerminalOf (step : StepFn) (s : State) : Prop :=
  step s = none

/-- Status-level already-terminal predicate. Running-to-stuck transitions are
not terminal non-steps; only inputs already marked `halted` or `stuck` are. -/
def terminalStatus : Programmable.Status → Bool
  | .running => false
  | .halted => true
  | .stuck _ => true

/-- State-level already-terminal predicate. -/
def terminal (s : State) : Bool :=
  terminalStatus s.status

@[simp] theorem terminalStatus_running :
    terminalStatus Programmable.Status.running = false := rfl

@[simp] theorem terminalStatus_halted :
    terminalStatus Programmable.Status.halted = true := rfl

@[simp] theorem terminalStatus_stuck (reason : Programmable.StuckReason) :
    terminalStatus (Programmable.Status.stuck reason) = true := rfl

@[simp] theorem terminal_running (pc : Programmable.Addr) (regs : Programmable.Regs)
    (mem : Programmable.Mem) :
    terminal ({ status := .running, pc, regs, mem } : State) = false := rfl

@[simp] theorem terminal_halted (pc : Programmable.Addr) (regs : Programmable.Regs)
    (mem : Programmable.Mem) :
    terminal ({ status := .halted, pc, regs, mem } : State) = true := rfl

@[simp] theorem terminal_stuck (reason : Programmable.StuckReason)
    (pc : Programmable.Addr) (regs : Programmable.Regs) (mem : Programmable.Mem) :
    terminal ({ status := .stuck reason, pc, regs, mem } : State) = true := rfl

/-- Read a register from a concrete state via the authoritative helper. -/
def readReg (s : State) (idx : Programmable.RegIndex) : Programmable.Word :=
  Programmable.readReg s.regs idx

/-- Update the register component via the authoritative helper. -/
def writeReg (s : State) (idx : Programmable.RegIndex) (value : Programmable.Word) : State :=
  { s with regs := Programmable.writeReg s.regs idx value }

@[simp] theorem readReg_x0 (s : State) :
    readReg s Programmable.x0 = 0#32 := by
  simp [readReg, Programmable.readReg]

@[simp] theorem writeReg_x0 (s : State) (value : Programmable.Word) :
    writeReg s Programmable.x0 value = s := by
  cases s
  simp [writeReg, Programmable.writeReg]

/-- Address of an instruction byte field in a concrete state. -/
def pcFieldAddr (s : State) (offset : Nat) : Programmable.Addr :=
  Programmable.pcFieldAddr s.pc offset

/-- Opcode byte at `pc + 0`. -/
def opByte (s : State) : Programmable.Byte :=
  Programmable.opByte s.mem s.pc

/-- Instruction byte field `a` at `pc + 1`. -/
def fieldA (s : State) : Programmable.Byte :=
  Programmable.fieldA s.mem s.pc

/-- Instruction byte field `b` at `pc + 2`. -/
def fieldB (s : State) : Programmable.Byte :=
  Programmable.fieldB s.mem s.pc

/-- Instruction byte field `c` at `pc + 3`. -/
def fieldC (s : State) : Programmable.Byte :=
  Programmable.fieldC s.mem s.pc

@[simp] theorem pcFieldAddr_zero (s : State) :
    pcFieldAddr s 0 = s.pc := by
  simp [pcFieldAddr, Programmable.pcFieldAddr]

/-- Fetch the four raw instruction bytes at the concrete state's program counter. -/
def instrBytes (s : State) : Encoding.InstrBytes :=
  { op := opByte s
    a := fieldA s
    b := fieldB s
    c := fieldC s }

/-- Decode fetched bytes through the existing non-authoritative encoding helper.

This helper is for executable/reference convenience only. Runtime semantics stay
anchored in raw bytes and `Programmable.C`. -/
def decodePrimitive? (s : State) : Except Encoding.DecodeError Encoding.PrimitiveInstruction :=
  Encoding.decodePrimitive? (instrBytes s)


/-! ## Pre-dispatch and handler contract substrate -/

/-- Ordinary opcode handlers are introduced one at a time after pre-dispatch. -/
inductive HandlerKind where
  | addi
  | add
  | lb
  | sb
  | beq
  | goto
  | slli
  | srli
  | srai
  | mul
  deriving DecidableEq, Repr

/-- Opcode byte assigned to each ordinary, non-HALT handler kind. -/
def HandlerKind.opcode : HandlerKind → Programmable.Byte
  | .addi => Programmable.addiOpcode
  | .add => Programmable.addOpcode
  | .lb => Programmable.lbOpcode
  | .sb => Programmable.sbOpcode
  | .beq => Programmable.beqOpcode
  | .goto => Programmable.gotoOpcode
  | .slli => Programmable.slliOpcode
  | .srli => Programmable.srliOpcode
  | .srai => Programmable.sraiOpcode
  | .mul => Programmable.mulOpcode

/-- Lightweight ordinary opcode descriptor for decoder-table coherence checks. -/
structure OpcodeSpec where
  kind : HandlerKind
  opcode : Programmable.Byte
  deriving DecidableEq, Repr

/-- Current ordinary, non-HALT opcode descriptors. -/
def ordinaryOpcodeSpecs : List OpcodeSpec :=
  [ { kind := .addi, opcode := HandlerKind.opcode .addi }
  , { kind := .add, opcode := HandlerKind.opcode .add }
  , { kind := .lb, opcode := HandlerKind.opcode .lb }
  , { kind := .sb, opcode := HandlerKind.opcode .sb }
  , { kind := .beq, opcode := HandlerKind.opcode .beq }
  , { kind := .goto, opcode := HandlerKind.opcode .goto }
  , { kind := .slli, opcode := HandlerKind.opcode .slli }
  , { kind := .srli, opcode := HandlerKind.opcode .srli }
  , { kind := .srai, opcode := HandlerKind.opcode .srai }
  , { kind := .mul, opcode := HandlerKind.opcode .mul }
  ]

/-- Map non-HALT opcode bytes to the ordinary handler family. -/
def handlerKindOfOpcode? (op : Programmable.Byte) : Option HandlerKind :=
  match op.toNat with
  | 1 => some .addi
  | 2 => some .add
  | 3 => some .lb
  | 4 => some .sb
  | 5 => some .beq
  | 6 => some .goto
  | 7 => some .slli
  | 8 => some .srli
  | 9 => some .srai
  | 10 => some .mul
  | _ => none

/-- Decoder soundness: a successful ordinary decode returns only the kind assigned to that opcode byte. -/
theorem handlerKindOfOpcode_sound
    {op : Programmable.Byte} {kind : HandlerKind}
    (h : handlerKindOfOpcode? op = some kind) :
    HandlerKind.opcode kind = op := by
  unfold handlerKindOfOpcode? at h
  split at h <;> simp_all [HandlerKind.opcode] <;>
    subst kind <;>
    apply BitVec.eq_of_toNat_eq <;>
    simp_all [Programmable.addiOpcode, Programmable.addOpcode, Programmable.lbOpcode,
      Programmable.sbOpcode, Programmable.beqOpcode, Programmable.gotoOpcode,
      Programmable.slliOpcode, Programmable.srliOpcode, Programmable.sraiOpcode,
      Programmable.mulOpcode]

/-- Decoder completeness for the current contiguous non-HALT opcode range. -/
theorem handlerKindOfOpcode_complete
    (op : Programmable.Byte)
    (hValid : Programmable.validOpcodeByte op = true)
    (hNotHalt : op ≠ Programmable.haltOpcode) :
    ∃ kind, handlerKindOfOpcode? op = some kind := by
  unfold Programmable.validOpcodeByte at hValid
  have hNat : op.toNat < Programmable.opcodeLimit := of_decide_eq_true hValid
  have hCases : op.toNat = 0 ∨ op.toNat = 1 ∨ op.toNat = 2 ∨ op.toNat = 3 ∨
      op.toNat = 4 ∨ op.toNat = 5 ∨ op.toNat = 6 ∨ op.toNat = 7 ∨ op.toNat = 8 ∨
      op.toNat = 9 ∨ op.toNat = 10 := by
    simp [Programmable.opcodeLimit] at hNat
    omega
  rcases hCases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · have hop : op = Programmable.haltOpcode := by
      apply BitVec.eq_of_toNat_eq
      simpa [Programmable.haltOpcode] using h0
    exact False.elim (hNotHalt hop)
  · have hop : op = Programmable.addiOpcode := by
      apply BitVec.eq_of_toNat_eq
      simpa [Programmable.addiOpcode] using h1
    exact ⟨.addi, by simp [handlerKindOfOpcode?, hop, Programmable.addiOpcode]⟩
  · have hop : op = Programmable.addOpcode := by
      apply BitVec.eq_of_toNat_eq
      simpa [Programmable.addOpcode] using h2
    exact ⟨.add, by simp [handlerKindOfOpcode?, hop, Programmable.addOpcode]⟩
  · have hop : op = Programmable.lbOpcode := by
      apply BitVec.eq_of_toNat_eq
      simpa [Programmable.lbOpcode] using h3
    exact ⟨.lb, by simp [handlerKindOfOpcode?, hop, Programmable.lbOpcode]⟩
  · have hop : op = Programmable.sbOpcode := by
      apply BitVec.eq_of_toNat_eq
      simpa [Programmable.sbOpcode] using h4
    exact ⟨.sb, by simp [handlerKindOfOpcode?, hop, Programmable.sbOpcode]⟩
  · have hop : op = Programmable.beqOpcode := by
      apply BitVec.eq_of_toNat_eq
      simpa [Programmable.beqOpcode] using h5
    exact ⟨.beq, by simp [handlerKindOfOpcode?, hop, Programmable.beqOpcode]⟩
  · have hop : op = Programmable.gotoOpcode := by
      apply BitVec.eq_of_toNat_eq
      simpa [Programmable.gotoOpcode] using h6
    exact ⟨.goto, by simp [handlerKindOfOpcode?, hop, Programmable.gotoOpcode]⟩
  · have hop : op = Programmable.slliOpcode := by
      apply BitVec.eq_of_toNat_eq
      simpa [Programmable.slliOpcode] using h7
    exact ⟨.slli, by simp [handlerKindOfOpcode?, hop, Programmable.slliOpcode]⟩
  · have hop : op = Programmable.srliOpcode := by
      apply BitVec.eq_of_toNat_eq
      simpa [Programmable.srliOpcode] using h8
    exact ⟨.srli, by simp [handlerKindOfOpcode?, hop, Programmable.srliOpcode]⟩
  · have hop : op = Programmable.sraiOpcode := by
      apply BitVec.eq_of_toNat_eq
      simpa [Programmable.sraiOpcode] using h9
    exact ⟨.srai, by simp [handlerKindOfOpcode?, hop, Programmable.sraiOpcode]⟩
  · have hop : op = Programmable.mulOpcode := by
      apply BitVec.eq_of_toNat_eq
      simpa [Programmable.mulOpcode] using h10
    exact ⟨.mul, by simp [handlerKindOfOpcode?, hop, Programmable.mulOpcode]⟩

/-- Every ordinary handler kind decodes from its assigned opcode byte. -/
theorem handlerKindOfOpcode_opcode (kind : HandlerKind) :
    handlerKindOfOpcode? (HandlerKind.opcode kind) = some kind := by
  cases kind <;> rfl

/-- Coherence: every ordinary handler opcode is currently valid. -/
theorem handlerKind_opcode_valid (kind : HandlerKind) :
    Programmable.validOpcodeByte (HandlerKind.opcode kind) = true := by
  cases kind <;> rfl

/-- Coherence: ordinary handler opcodes are disjoint from HALT. -/
theorem handlerKind_opcode_not_halt (kind : HandlerKind) :
    HandlerKind.opcode kind ≠ Programmable.haltOpcode := by
  cases kind <;> decide

/-- HALT is excluded from ordinary handler decoding. -/
theorem handlerKindOfOpcode_halt_none :
    handlerKindOfOpcode? Programmable.haltOpcode = none := by
  rfl

/-- Ordinary handler opcode assignment is injective. -/
theorem handlerKind_opcode_injective {k₁ k₂ : HandlerKind}
    (h : HandlerKind.opcode k₁ = HandlerKind.opcode k₂) :
    k₁ = k₂ := by
  have hrt₁ := handlerKindOfOpcode_opcode k₁
  have hrt₂ := handlerKindOfOpcode_opcode k₂
  rw [h] at hrt₁
  rw [hrt₂] at hrt₁
  exact Option.some.inj hrt₁.symm

example : ordinaryOpcodeSpecs.length = 10 := by native_decide
example : Programmable.validOpcodeByte 0x0b#8 = false := by native_decide
example : handlerKindOfOpcode? Programmable.haltOpcode = none := by native_decide
example : handlerKindOfOpcode? (HandlerKind.opcode .srai) = some .srai := by native_decide
example : handlerKindOfOpcode? (HandlerKind.opcode .mul) = some .mul := by native_decide

/-- Pre-dispatch cases before ordinary opcode semantics. -/
inductive DispatchCase where
  | terminal
  | misalignedPc
  | invalidOpcode
  | halt
  | handler (kind : HandlerKind)
  deriving DecidableEq, Repr

/-- Replace only the status component of a concrete state. -/
def withStatus (s : State) (status : Programmable.Status) : State :=
  { s with status := status }

/-- Concrete halted successor used by pre-dispatch `HALT`. -/
def haltedState (s : State) : State :=
  withStatus s .halted

/-- Concrete stuck successor used by pre-dispatch errors. -/
def stuckState (s : State) (reason : Programmable.StuckReason) : State :=
  withStatus s (.stuck reason)

/-- Pre-dispatch priority for the concrete reference.

This intentionally stops at ordinary opcode handler selection. Register-field
validity and per-opcode state updates belong to the handler commits. -/
def dispatchCase (s : State) : DispatchCase :=
  match s.status with
  | .halted => .terminal
  | .stuck _ => .terminal
  | .running =>
      if Programmable.pcAligned s.pc then
        if Programmable.validOpcodeByte (opByte s) then
          if opByte s = Programmable.haltOpcode then
            .halt
          else
            match handlerKindOfOpcode? (opByte s) with
            | some kind => .handler kind
            | none => .invalidOpcode
        else
          .invalidOpcode
      else
        .misalignedPc

/-- Ordinary opcode handler family. Later commits replace individual handlers
with real opcode semantics. The family is total so `stepWithHandlers` never uses
`none` for a running state whose ordinary opcode handler has not yet been proved. -/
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

/-- Apply the selected ordinary opcode handler. -/
def HandlerFamily.apply (handlers : HandlerFamily) : HandlerKind → State → State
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

/-- Entry/priority condition for an ordinary handler selected by pre-dispatch. -/
def HandlerEntryCondition (kind : HandlerKind) (s : State) : Prop :=
  s.status = .running ∧
  Programmable.pcAligned s.pc = true ∧
  Programmable.validOpcodeByte (opByte s) = true ∧
  opByte s ≠ Programmable.haltOpcode ∧
  handlerKindOfOpcode? (opByte s) = some kind

/-- If pre-dispatch selects an ordinary handler, its entry/priority condition holds. -/
theorem dispatchCase_handler_entry
    {s : State} {kind : HandlerKind}
    (h : dispatchCase s = .handler kind) :
    HandlerEntryCondition kind s := by
  cases s with
  | mk status pc regs mem =>
      cases status with
      | running =>
          unfold dispatchCase at h
          unfold HandlerEntryCondition
          by_cases hAlign : Programmable.pcAligned pc = true
          · simp [hAlign] at h ⊢
            by_cases hValid : Programmable.validOpcodeByte
                (opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)) = true
            · simp [hValid] at h ⊢
              by_cases hHalt :
                  opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State) =
                    Programmable.haltOpcode
              · simp [hHalt] at h
              · simp [hHalt] at h ⊢
                cases hKind : handlerKindOfOpcode?
                    (opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)) with
                | none =>
                    simp [hKind] at h
                | some selected =>
                    simp [hKind] at h
                    subst kind
                    simp
            · simp [hValid] at h
          · simp [hAlign] at h
      | halted =>
          simp [dispatchCase] at h
      | stuck reason =>
          simp [dispatchCase] at h

/-- Parameterized step shape used before all ordinary opcode handlers land.

This is deliberately not the final `Concrete.step`. It composes the completed
pre-dispatch semantics with a supplied ordinary-handler family, preserving the
r4 invariant that `none` is reserved only for already-terminal inputs. -/
def stepWithHandlers (handlers : HandlerFamily) : StepFn := fun s =>
  match dispatchCase s with
  | .terminal => none
  | .misalignedPc => some (stuckState s .misalignedPc)
  | .invalidOpcode => some (stuckState s .invalidOpcode)
  | .halt => some (haltedState s)
  | .handler kind => some (handlers.apply kind s)

/-- A parameterized step returns `none` exactly for the pre-dispatch terminal case. -/
theorem stepWithHandlers_none_iff_dispatch_terminal
    (handlers : HandlerFamily) (s : State) :
    stepWithHandlers handlers s = none ↔ dispatchCase s = .terminal := by
  generalize hcase : dispatchCase s = c
  cases c <;> simp [stepWithHandlers, hcase, HandlerFamily.apply]

/-- Pre-dispatch terminal cases are exactly already-terminal states. -/
theorem dispatchCase_terminal_iff (s : State) :
    dispatchCase s = .terminal ↔ terminal s = true := by
  cases s with
  | mk status pc regs mem =>
      cases status with
      | running =>
          constructor
          · intro h
            have hnot :
                dispatchCase ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)
                  ≠ .terminal := by
              unfold dispatchCase
              by_cases hAlign : Programmable.pcAligned pc = true
              · simp [hAlign]
                by_cases hValid : Programmable.validOpcodeByte
                    (opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)) = true
                · simp [hValid]
                  by_cases hHalt :
                      opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State) =
                        Programmable.haltOpcode
                  · simp [hHalt]
                  · simp [hHalt]
                    cases handlerKindOfOpcode?
                        (opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)) <;>
                      simp
                · simp [hValid]
              · simp [hAlign]
            exact False.elim (hnot h)
          · intro h
            simp [terminal, terminalStatus] at h
      | halted =>
          simp [dispatchCase, terminal, terminalStatus]
      | stuck reason =>
          simp [dispatchCase, terminal, terminalStatus]

/-- Integration theorem: for the parameterized pre-dispatch step, `none` means
exactly that the input state was already terminal. -/
theorem stepWithHandlers_terminal_iff (handlers : HandlerFamily) (s : State) :
    TerminalOf (stepWithHandlers handlers) s ↔ terminal s = true := by
  unfold TerminalOf
  rw [stepWithHandlers_none_iff_dispatch_terminal, dispatchCase_terminal_iff]

/-- Handler integration theorem: if pre-dispatch selects a handler, the
parameterized step delegates to that handler and returns `some`. -/
theorem stepWithHandlers_handler
    (handlers : HandlerFamily) (s : State) (kind : HandlerKind)
    (h : dispatchCase s = .handler kind) :
    stepWithHandlers handlers s = some (handlers.apply kind s) := by
  simp [stepWithHandlers, h]

theorem stepWithHandlers_misaligned
    (handlers : HandlerFamily) (s : State)
    (h : dispatchCase s = .misalignedPc) :
    stepWithHandlers handlers s = some (stuckState s .misalignedPc) := by
  simp [stepWithHandlers, h]

theorem stepWithHandlers_invalidOpcode
    (handlers : HandlerFamily) (s : State)
    (h : dispatchCase s = .invalidOpcode) :
    stepWithHandlers handlers s = some (stuckState s .invalidOpcode) := by
  simp [stepWithHandlers, h]

theorem stepWithHandlers_halt
    (handlers : HandlerFamily) (s : State)
    (h : dispatchCase s = .halt) :
    stepWithHandlers handlers s = some (haltedState s) := by
  simp [stepWithHandlers, h]


/-- Identity ordinary handlers for pre-dispatch examples and tests only. -/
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


/-! ## LB handler -/

/-- LB register-field validity at the concrete handler boundary. -/
def lbRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s)

/-- Concrete unbounded LB handler.

This reuses `Programmable.lbRegs` for the register update. Invalid register
fields get stuck before any architectural update, matching `Programmable.C`'s
LB invalid-register edge. -/
def lbHandler (s : State) : State :=
  if lbRegistersValid s then
    { status := .running
      pc := Programmable.fallthroughPc s.pc
      regs := Programmable.lbRegs s.regs s.mem s.pc
      mem := s.mem }
  else
    stuckState s .invalidRegister

/-- Install the concrete LB handler into an existing handler family. -/
def withLbHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with lb := lbHandler }

@[simp] theorem withLbHandler_apply_lb (handlers : HandlerFamily) (s : State) :
    (withLbHandler handlers).apply .lb s = lbHandler s := rfl

/-- Valid-register LB handler shape. -/
theorem lbHandler_valid
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    lbHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.lbRegs s.regs s.mem s.pc
        mem := s.mem } := by
  simp [lbHandler, lbRegistersValid, hRd, hRs1]

/-- Invalid-register LB handler shape. -/
theorem lbHandler_invalidRegister
    (s : State)
    (h : lbRegistersValid s = false) :
    lbHandler s = stuckState s .invalidRegister := by
  simp [lbHandler, h]

/-- Concrete LB valid-register handler has the same control result as the
authoritative LB transition. -/
theorem lbHandler_valid_control
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (lbHandler s).status =
      (Programmable.lbTransition.nextConfig (toConfig s)).control := by
  cases s
  simp [lbHandler_valid, hRd, hRs1, toConfig, SymbolicTransition.nextConfig,
    Programmable.lbTransition]

/-- Concrete LB valid-register handler advances to the same fallthrough pc as
the authoritative LB transition. -/
theorem lbHandler_valid_pc
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (lbHandler s).pc = Programmable.fallthroughPc s.pc := by
  simp [lbHandler_valid, hRd, hRs1]

/-- Concrete LB valid-register handler reuses the authoritative register update. -/
theorem lbHandler_valid_regs
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (lbHandler s).regs = Programmable.lbRegs s.regs s.mem s.pc := by
  simp [lbHandler_valid, hRd, hRs1]

/-- Concrete LB valid-register handler preserves memory, matching the
authoritative LB frame theorem. -/
theorem lbHandler_valid_mem
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (lbHandler s).mem = s.mem := by
  simp [lbHandler_valid, hRd, hRs1]


/-- Handler-kind selection for LB is equivalent to the raw LB opcode in the
current opcode table. -/
theorem handlerKindOfOpcode_lb
    {op : Programmable.Byte}
    (h : handlerKindOfOpcode? op = some HandlerKind.lb) :
    op = Programmable.lbOpcode := by
  simpa [HandlerKind.opcode] using (handlerKindOfOpcode_sound h).symm

/-- For a well-formed LB entry state, the authoritative LB edge denotes its own
next configuration. The concrete handler above uses the same `fallthroughPc`,
`lbRegs`, and memory frame helpers as that edge. -/
theorem lb_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.lbOpcode)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.lbTransition.denotes (toConfig s)
      (Programmable.lbTransition.nextConfig (toConfig s)) := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      exact Programmable.lb_step_denotes pc regs mem hAlign hOp hRd hRs1


/-- Handler-entry form of `lb_authority_denotes`. -/
theorem lb_authority_denotes_of_entry
    (s : State)
    (hEntry : HandlerEntryCondition .lb s)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.lbTransition.denotes (toConfig s)
      (Programmable.lbTransition.nextConfig (toConfig s)) := by
  rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
  exact lb_authority_denotes s hStatus hAlign (handlerKindOfOpcode_lb hKind) hRd hRs1

/-- Concrete LB invalid-register handler has the same control result as the
authoritative invalid-register LB transition. -/
theorem lbHandler_invalidRegister_control
    (s : State)
    (h : lbRegistersValid s = false) :
    (lbHandler s).status =
      (Programmable.lbInvalidRegisterTransition.nextConfig (toConfig s)).control := by
  cases s
  simp [lbHandler_invalidRegister, h, stuckState, withStatus, toConfig,
    SymbolicTransition.nextConfig, Programmable.lbInvalidRegisterTransition]

/-- Concrete LB invalid-register handler preserves pc/registers/memory before
getting stuck, matching `Programmable.invalid_register_stuck_lb`. -/
theorem lbHandler_invalidRegister_shape
    (s : State)
    (h : lbRegistersValid s = false) :
    lbHandler s = stuckState s .invalidRegister :=
  lbHandler_invalidRegister s h

/-- If pre-dispatch selects LB, then the handler family with LB installed steps
through `lbHandler`. -/
theorem stepWithLbHandler
    (handlers : HandlerFamily) (s : State)
    (h : dispatchCase s = .handler .lb) :
    stepWithHandlers (withLbHandler handlers) s = some (lbHandler s) := by
  simpa using stepWithHandlers_handler (withLbHandler handlers) s .lb h

/-- LB's x0 destination behavior is inherited from the authoritative helper. -/
theorem lbHandler_x0_destination_ignored
    (s : State)
    (hRd : Programmable.lbRd s.mem s.pc = Programmable.x0)
    (hRdValid : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1Valid : Programmable.validRegisterByte (fieldB s) = true) :
    (lbHandler s).regs = s.regs := by
  rw [lbHandler_valid_regs s hRdValid hRs1Valid]
  exact Programmable.lb_x0_destination_ignored s.pc s.regs s.mem hRd


/-! ## SB handler -/

/-- SB register-field validity at the concrete handler boundary. Field A is
`rs2`; field B is `rs1`. -/
def sbRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s)

/-- Concrete unbounded SB handler.

This reuses `Programmable.sbMem` for the memory update. Invalid register fields
get stuck before any architectural update, matching `Programmable.C`'s SB
invalid-register edge. -/
def sbHandler (s : State) : State :=
  if sbRegistersValid s then
    { status := .running
      pc := Programmable.fallthroughPc s.pc
      regs := s.regs
      mem := Programmable.sbMem s.regs s.mem s.pc }
  else
    stuckState s .invalidRegister

/-- Install the concrete SB handler into an existing handler family. -/
def withSbHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with sb := sbHandler }

@[simp] theorem withSbHandler_apply_sb (handlers : HandlerFamily) (s : State) :
    (withSbHandler handlers).apply .sb s = sbHandler s := rfl

/-- Valid-register SB handler shape. -/
theorem sbHandler_valid
    (s : State)
    (hRs2 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    sbHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := s.regs
        mem := Programmable.sbMem s.regs s.mem s.pc } := by
  simp [sbHandler, sbRegistersValid, hRs2, hRs1]

/-- Invalid-register SB handler shape. -/
theorem sbHandler_invalidRegister
    (s : State)
    (h : sbRegistersValid s = false) :
    sbHandler s = stuckState s .invalidRegister := by
  simp [sbHandler, h]

/-- Concrete SB valid-register handler has the same control result as the
authoritative SB transition. -/
theorem sbHandler_valid_control
    (s : State)
    (hRs2 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (sbHandler s).status =
      (Programmable.sbTransition.nextConfig (toConfig s)).control := by
  cases s
  simp [sbHandler_valid, hRs2, hRs1, toConfig, SymbolicTransition.nextConfig,
    Programmable.sbTransition]

/-- Concrete SB valid-register handler advances to the same fallthrough pc as
the authoritative SB transition. -/
theorem sbHandler_valid_pc
    (s : State)
    (hRs2 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (sbHandler s).pc = Programmable.fallthroughPc s.pc := by
  simp [sbHandler_valid, hRs2, hRs1]

/-- Concrete SB valid-register handler preserves registers. -/
theorem sbHandler_valid_regs
    (s : State)
    (hRs2 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (sbHandler s).regs = s.regs := by
  simp [sbHandler_valid, hRs2, hRs1]

/-- Concrete SB valid-register handler reuses the authoritative memory update. -/
theorem sbHandler_valid_mem
    (s : State)
    (hRs2 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (sbHandler s).mem = Programmable.sbMem s.regs s.mem s.pc := by
  simp [sbHandler_valid, hRs2, hRs1]

/-- Handler-kind selection for SB is equivalent to the raw SB opcode in the
current opcode table. -/
theorem handlerKindOfOpcode_sb
    {op : Programmable.Byte}
    (h : handlerKindOfOpcode? op = some HandlerKind.sb) :
    op = Programmable.sbOpcode := by
  simpa [HandlerKind.opcode] using (handlerKindOfOpcode_sound h).symm

/-- For a well-formed SB entry state, the authoritative SB edge denotes its own
next configuration. The concrete handler above uses the same `fallthroughPc`,
register frame, and `sbMem` helper as that edge. -/
theorem sb_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.sbOpcode)
    (hRs2 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.sbTransition.denotes (toConfig s)
      (Programmable.sbTransition.nextConfig (toConfig s)) := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      exact Programmable.sb_step_denotes pc regs mem hAlign hOp hRs2 hRs1

/-- Handler-entry form of `sb_authority_denotes`. -/
theorem sb_authority_denotes_of_entry
    (s : State)
    (hEntry : HandlerEntryCondition .sb s)
    (hRs2 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.sbTransition.denotes (toConfig s)
      (Programmable.sbTransition.nextConfig (toConfig s)) := by
  rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
  exact sb_authority_denotes s hStatus hAlign (handlerKindOfOpcode_sb hKind) hRs2 hRs1

/-- Concrete SB invalid-register handler has the same control result as the
authoritative invalid-register SB transition. -/
theorem sbHandler_invalidRegister_control
    (s : State)
    (h : sbRegistersValid s = false) :
    (sbHandler s).status =
      (Programmable.sbInvalidRegisterTransition.nextConfig (toConfig s)).control := by
  cases s
  simp [sbHandler_invalidRegister, h, stuckState, withStatus, toConfig,
    SymbolicTransition.nextConfig, Programmable.sbInvalidRegisterTransition]

/-- Concrete SB invalid-register handler preserves pc/registers/memory before
getting stuck, matching `Programmable.invalid_register_stuck_sb`. -/
theorem sbHandler_invalidRegister_shape
    (s : State)
    (h : sbRegistersValid s = false) :
    sbHandler s = stuckState s .invalidRegister :=
  sbHandler_invalidRegister s h

/-- If pre-dispatch selects SB, then the handler family with SB installed steps
through `sbHandler`. -/
theorem stepWithSbHandler
    (handlers : HandlerFamily) (s : State)
    (h : dispatchCase s = .handler .sb) :
    stepWithHandlers (withSbHandler handlers) s = some (sbHandler s) := by
  simpa using stepWithHandlers_handler (withSbHandler handlers) s .sb h

/-- SB stores the low byte of the source register. -/
theorem sbHandler_low8_store
    (s : State)
    (hRs2 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (sbHandler s).mem (Programmable.sbAddr s.regs s.mem s.pc) =
      Programmable.low8 (Programmable.readReg s.regs (Programmable.sbRs2 s.mem s.pc)) := by
  rw [sbHandler_valid_mem s hRs2 hRs1]
  exact Programmable.sb_low8_store s.pc s.regs s.mem


/-! ## ADDI handler -/

/-- ADDI register-field validity at the concrete handler boundary. -/
def addiRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s)

/-- Concrete unbounded ADDI handler.

This reuses `Programmable.addiRegs` for the register update. Invalid register
fields get stuck before any architectural update, matching `Programmable.C`'s
ADDI invalid-register edge. -/
def addiHandler (s : State) : State :=
  if addiRegistersValid s then
    { status := .running
      pc := Programmable.fallthroughPc s.pc
      regs := Programmable.addiRegs s.regs s.mem s.pc
      mem := s.mem }
  else
    stuckState s .invalidRegister

/-- Install the concrete ADDI handler into an existing handler family. -/
def withAddiHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with addi := addiHandler }

@[simp] theorem withAddiHandler_apply_addi (handlers : HandlerFamily) (s : State) :
    (withAddiHandler handlers).apply .addi s = addiHandler s := rfl

/-- Valid-register ADDI handler shape. -/
theorem addiHandler_valid
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    addiHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.addiRegs s.regs s.mem s.pc
        mem := s.mem } := by
  simp [addiHandler, addiRegistersValid, hRd, hRs1]

/-- Invalid-register ADDI handler shape. -/
theorem addiHandler_invalidRegister
    (s : State)
    (h : addiRegistersValid s = false) :
    addiHandler s = stuckState s .invalidRegister := by
  simp [addiHandler, h]

/-- Concrete ADDI valid-register handler has the same control result as the
authoritative ADDI transition. -/
theorem addiHandler_valid_control
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (addiHandler s).status =
      (Programmable.addiTransition.nextConfig (toConfig s)).control := by
  cases s
  simp [addiHandler_valid, hRd, hRs1, toConfig, SymbolicTransition.nextConfig,
    Programmable.addiTransition]

/-- Concrete ADDI valid-register handler advances to the same fallthrough pc as
the authoritative ADDI transition. -/
theorem addiHandler_valid_pc
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (addiHandler s).pc = Programmable.fallthroughPc s.pc := by
  simp [addiHandler_valid, hRd, hRs1]

/-- Concrete ADDI valid-register handler reuses the authoritative register update. -/
theorem addiHandler_valid_regs
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (addiHandler s).regs = Programmable.addiRegs s.regs s.mem s.pc := by
  simp [addiHandler_valid, hRd, hRs1]

/-- Concrete ADDI valid-register handler preserves memory, matching the
authoritative ADDI frame theorem. -/
theorem addiHandler_valid_mem
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (addiHandler s).mem = s.mem := by
  simp [addiHandler_valid, hRd, hRs1]

/-- Handler-kind selection for ADDI is equivalent to the raw ADDI opcode in the
current opcode table. -/
theorem handlerKindOfOpcode_addi
    {op : Programmable.Byte}
    (h : handlerKindOfOpcode? op = some HandlerKind.addi) :
    op = Programmable.addiOpcode := by
  simpa [HandlerKind.opcode] using (handlerKindOfOpcode_sound h).symm

/-- For a well-formed ADDI entry state, the authoritative ADDI edge denotes its
own next configuration. The concrete handler above uses the same `fallthroughPc`,
`addiRegs`, and memory frame helpers as that edge. -/
theorem addi_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.addiOpcode)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.addiTransition.denotes (toConfig s)
      (Programmable.addiTransition.nextConfig (toConfig s)) := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      exact Programmable.addi_step_denotes pc regs mem hAlign hOp hRd hRs1

/-- Handler-entry form of `addi_authority_denotes`. -/
theorem addi_authority_denotes_of_entry
    (s : State)
    (hEntry : HandlerEntryCondition .addi s)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.addiTransition.denotes (toConfig s)
      (Programmable.addiTransition.nextConfig (toConfig s)) := by
  rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
  exact addi_authority_denotes s hStatus hAlign (handlerKindOfOpcode_addi hKind) hRd hRs1

/-- Concrete ADDI invalid-register handler has the same control result as the
authoritative invalid-register ADDI transition. -/
theorem addiHandler_invalidRegister_control
    (s : State)
    (h : addiRegistersValid s = false) :
    (addiHandler s).status =
      (Programmable.addiInvalidRegisterTransition.nextConfig (toConfig s)).control := by
  cases s
  simp [addiHandler_invalidRegister, h, stuckState, withStatus, toConfig,
    SymbolicTransition.nextConfig, Programmable.addiInvalidRegisterTransition]

/-- Concrete ADDI invalid-register handler preserves pc/registers/memory before
getting stuck, matching `Programmable.invalid_register_stuck_addi`. -/
theorem addiHandler_invalidRegister_shape
    (s : State)
    (h : addiRegistersValid s = false) :
    addiHandler s = stuckState s .invalidRegister :=
  addiHandler_invalidRegister s h

/-- If pre-dispatch selects ADDI, then the handler family with ADDI installed
steps through `addiHandler`. -/
theorem stepWithAddiHandler
    (handlers : HandlerFamily) (s : State)
    (h : dispatchCase s = .handler .addi) :
    stepWithHandlers (withAddiHandler handlers) s = some (addiHandler s) := by
  simpa using stepWithHandlers_handler (withAddiHandler handlers) s .addi h

/-- ADDI's x0 destination behavior is inherited from the authoritative helper. -/
theorem addiHandler_x0_destination_ignored
    (s : State)
    (hRd : Programmable.addiRd s.mem s.pc = Programmable.x0)
    (hRdValid : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1Valid : Programmable.validRegisterByte (fieldB s) = true) :
    (addiHandler s).regs = s.regs := by
  rw [addiHandler_valid_regs s hRdValid hRs1Valid]
  exact Programmable.addi_x0_destination_ignored s.pc s.regs s.mem hRd

/-- ADDI's x0 source behavior is inherited from the authoritative helper. -/
theorem addiHandler_x0_source_reads_zero
    (s : State)
    (hRs1 : Programmable.addiRs1 s.mem s.pc = Programmable.x0) :
    Programmable.addiValue s.regs s.mem s.pc = Programmable.sext8to32 (fieldC s) :=
  Programmable.addi_x0_source_reads_zero s.pc s.regs s.mem hRs1




/-! ## SLLI handler -/

/-- SLLI register-field validity at the concrete handler boundary. -/
def slliRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s)

/-- Concrete unbounded SLLI handler.

This reuses `Programmable.slliRegs` for the register update. Invalid register
fields get stuck before any architectural update, matching `Programmable.C`'s
SLLI invalid-register edge. -/
def slliHandler (s : State) : State :=
  if slliRegistersValid s then
    { status := .running
      pc := Programmable.fallthroughPc s.pc
      regs := Programmable.slliRegs s.regs s.mem s.pc
      mem := s.mem }
  else
    stuckState s .invalidRegister

/-- Install the concrete SLLI handler into an existing handler family. -/
def withSlliHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with slli := slliHandler }

@[simp] theorem withSlliHandler_apply_slli (handlers : HandlerFamily) (s : State) :
    (withSlliHandler handlers).apply .slli s = slliHandler s := rfl

/-- Valid-register SLLI handler shape. -/
theorem slliHandler_valid
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    slliHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.slliRegs s.regs s.mem s.pc
        mem := s.mem } := by
  simp [slliHandler, slliRegistersValid, hRd, hRs1]

/-- Invalid-register SLLI handler shape. -/
theorem slliHandler_invalidRegister
    (s : State)
    (h : slliRegistersValid s = false) :
    slliHandler s = stuckState s .invalidRegister := by
  simp [slliHandler, h]

/-- Concrete SLLI valid-register handler advances to the same fallthrough pc as
the authoritative SLLI transition. -/
theorem slliHandler_valid_pc
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (slliHandler s).pc = Programmable.fallthroughPc s.pc := by
  simp [slliHandler_valid, hRd, hRs1]

/-- Concrete SLLI valid-register handler reuses the authoritative register update. -/
theorem slliHandler_valid_regs
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (slliHandler s).regs = Programmable.slliRegs s.regs s.mem s.pc := by
  simp [slliHandler_valid, hRd, hRs1]

/-- Concrete SLLI valid-register handler preserves memory. -/
theorem slliHandler_valid_mem
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (slliHandler s).mem = s.mem := by
  simp [slliHandler_valid, hRd, hRs1]

/-- Handler-kind selection for SLLI is equivalent to the raw SLLI opcode in the
current opcode table. -/
theorem handlerKindOfOpcode_slli
    {op : Programmable.Byte}
    (h : handlerKindOfOpcode? op = some HandlerKind.slli) :
    op = Programmable.slliOpcode := by
  simpa [HandlerKind.opcode] using (handlerKindOfOpcode_sound h).symm

/-- For a well-formed SLLI entry state, the authoritative SLLI edge denotes its
own next configuration. -/
theorem slli_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.slliOpcode)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.slliTransition.denotes (toConfig s)
      (Programmable.slliTransition.nextConfig (toConfig s)) := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      exact Programmable.slli_step_denotes pc regs mem hAlign hOp hRd hRs1

/-- Handler-entry form of `slli_authority_denotes`. -/
theorem slli_authority_denotes_of_entry
    (s : State)
    (hEntry : HandlerEntryCondition .slli s)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.slliTransition.denotes (toConfig s)
      (Programmable.slliTransition.nextConfig (toConfig s)) := by
  rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
  exact slli_authority_denotes s hStatus hAlign (handlerKindOfOpcode_slli hKind) hRd hRs1

/-- Concrete SLLI invalid-register handler preserves pc/registers/memory before
getting stuck. -/
theorem slliHandler_invalidRegister_shape
    (s : State)
    (h : slliRegistersValid s = false) :
    slliHandler s = stuckState s .invalidRegister :=
  slliHandler_invalidRegister s h

/-- If pre-dispatch selects SLLI, then the handler family with SLLI installed
steps through `slliHandler`. -/
theorem stepWithSlliHandler
    (handlers : HandlerFamily) (s : State)
    (h : dispatchCase s = .handler .slli) :
    stepWithHandlers (withSlliHandler handlers) s = some (slliHandler s) := by
  simpa using stepWithHandlers_handler (withSlliHandler handlers) s .slli h



/-! ## SRLI handler -/

/-- SRLI register-field validity at the concrete handler boundary. -/
def srliRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s)

/-- Concrete unbounded SRLI handler.

This reuses `Programmable.srliRegs` for the register update. Invalid register
fields preserve the concrete state except for `invalidRegister`, matching the
SRLI invalid-register edge. -/
def srliHandler (s : State) : State :=
  if srliRegistersValid s then
    { status := .running
      pc := Programmable.fallthroughPc s.pc
      regs := Programmable.srliRegs s.regs s.mem s.pc
      mem := s.mem }
  else
    stuckState s .invalidRegister

/-- Install the concrete SRLI handler into an existing handler family. -/
def withSrliHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with srli := srliHandler }

@[simp] theorem withSrliHandler_apply_srli (handlers : HandlerFamily) (s : State) :
    (withSrliHandler handlers).apply .srli s = srliHandler s := rfl

/-- Valid-register SRLI handler shape. -/
theorem srliHandler_valid
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    srliHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.srliRegs s.regs s.mem s.pc
        mem := s.mem } := by
  simp [srliHandler, srliRegistersValid, hRd, hRs1]

/-- Invalid-register SRLI handler shape. -/
theorem srliHandler_invalidRegister
    (s : State)
    (h : srliRegistersValid s = false) :
    srliHandler s = stuckState s .invalidRegister := by
  simp [srliHandler, h]

/-- Concrete SRLI valid-register handler advances to the same fallthrough pc as
the authoritative SRLI transition. -/
theorem srliHandler_valid_pc
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (srliHandler s).pc = Programmable.fallthroughPc s.pc := by
  simp [srliHandler_valid, hRd, hRs1]

/-- Concrete SRLI valid-register handler reuses the authoritative register update. -/
theorem srliHandler_valid_regs
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (srliHandler s).regs = Programmable.srliRegs s.regs s.mem s.pc := by
  simp [srliHandler_valid, hRd, hRs1]

/-- Concrete SRLI valid-register handler preserves memory. -/
theorem srliHandler_valid_mem
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (srliHandler s).mem = s.mem := by
  simp [srliHandler_valid, hRd, hRs1]

/-- Handler-kind selection for SRLI is equivalent to the raw SRLI opcode in the
reachable `.srli` case. -/
theorem handlerKindOfOpcode_srli
    {op : Programmable.Byte}
    (h : handlerKindOfOpcode? op = some HandlerKind.srli) :
    op = Programmable.srliOpcode := by
  simpa [HandlerKind.opcode] using (handlerKindOfOpcode_sound h).symm

/-- For a well-formed SRLI entry state, the authoritative SRLI edge denotes its
own next configuration. -/
theorem srli_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.srliOpcode)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.srliTransition.denotes (toConfig s)
      (Programmable.srliTransition.nextConfig (toConfig s)) := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      exact Programmable.srli_step_denotes pc regs mem hAlign hOp hRd hRs1

/-- Handler-entry form of `srli_authority_denotes`. -/
theorem srli_authority_denotes_of_entry
    (s : State)
    (hEntry : HandlerEntryCondition .srli s)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.srliTransition.denotes (toConfig s)
      (Programmable.srliTransition.nextConfig (toConfig s)) := by
  rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
  exact srli_authority_denotes s hStatus hAlign (handlerKindOfOpcode_srli hKind) hRd hRs1

/-- Concrete SRLI invalid-register handler preserves pc/registers/memory before
getting stuck. -/
theorem srliHandler_invalidRegister_shape
    (s : State)
    (h : srliRegistersValid s = false) :
    srliHandler s = stuckState s .invalidRegister :=
  srliHandler_invalidRegister s h

/-- If pre-dispatch selects SRLI, then the handler family with SRLI installed
steps through `srliHandler`. -/
theorem stepWithSrliHandler
    (handlers : HandlerFamily) (s : State)
    (h : dispatchCase s = .handler .srli) :
    stepWithHandlers (withSrliHandler handlers) s = some (srliHandler s) := by
  simpa using stepWithHandlers_handler (withSrliHandler handlers) s .srli h



/-! ## SRAI handler -/

/-- SRAI register-field validity at the concrete handler boundary. -/
def sraiRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s)

/-- Concrete unbounded SRAI handler.

This reuses `Programmable.sraiRegs` for the register update. Invalid register
fields preserve the concrete state except for `invalidRegister`, matching the
SRAI invalid-register edge. -/
def sraiHandler (s : State) : State :=
  if sraiRegistersValid s then
    { status := .running
      pc := Programmable.fallthroughPc s.pc
      regs := Programmable.sraiRegs s.regs s.mem s.pc
      mem := s.mem }
  else
    stuckState s .invalidRegister

/-- Install the concrete SRAI handler into an existing handler family. -/
def withSraiHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with srai := sraiHandler }

@[simp] theorem withSraiHandler_apply_srai (handlers : HandlerFamily) (s : State) :
    (withSraiHandler handlers).apply .srai s = sraiHandler s := rfl

/-- Valid-register SRAI handler shape. -/
theorem sraiHandler_valid
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    sraiHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.sraiRegs s.regs s.mem s.pc
        mem := s.mem } := by
  simp [sraiHandler, sraiRegistersValid, hRd, hRs1]

/-- Invalid-register SRAI handler shape. -/
theorem sraiHandler_invalidRegister
    (s : State)
    (h : sraiRegistersValid s = false) :
    sraiHandler s = stuckState s .invalidRegister := by
  simp [sraiHandler, h]

/-- Concrete SRAI valid-register handler advances to the same fallthrough pc as
the authoritative SRAI transition. -/
theorem sraiHandler_valid_pc
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (sraiHandler s).pc = Programmable.fallthroughPc s.pc := by
  simp [sraiHandler_valid, hRd, hRs1]

/-- Concrete SRAI valid-register handler reuses the authoritative register update. -/
theorem sraiHandler_valid_regs
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (sraiHandler s).regs = Programmable.sraiRegs s.regs s.mem s.pc := by
  simp [sraiHandler_valid, hRd, hRs1]

/-- Concrete SRAI valid-register handler preserves memory. -/
theorem sraiHandler_valid_mem
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    (sraiHandler s).mem = s.mem := by
  simp [sraiHandler_valid, hRd, hRs1]

/-- Handler-kind selection for SRAI is equivalent to the raw SRAI opcode in the
reachable `.srai` case. -/
theorem handlerKindOfOpcode_srai
    {op : Programmable.Byte}
    (h : handlerKindOfOpcode? op = some HandlerKind.srai) :
    op = Programmable.sraiOpcode := by
  simpa [HandlerKind.opcode] using (handlerKindOfOpcode_sound h).symm

/-- For a well-formed SRAI entry state, the authoritative SRAI edge denotes its
own next configuration. -/
theorem srai_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.sraiOpcode)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.sraiTransition.denotes (toConfig s)
      (Programmable.sraiTransition.nextConfig (toConfig s)) := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      exact Programmable.srai_step_denotes pc regs mem hAlign hOp hRd hRs1

/-- Handler-entry form of `srai_authority_denotes`. -/
theorem srai_authority_denotes_of_entry
    (s : State)
    (hEntry : HandlerEntryCondition .srai s)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.sraiTransition.denotes (toConfig s)
      (Programmable.sraiTransition.nextConfig (toConfig s)) := by
  rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
  exact srai_authority_denotes s hStatus hAlign (handlerKindOfOpcode_srai hKind) hRd hRs1

/-- Concrete SRAI invalid-register handler preserves pc/registers/memory before
getting stuck. -/
theorem sraiHandler_invalidRegister_shape
    (s : State)
    (h : sraiRegistersValid s = false) :
    sraiHandler s = stuckState s .invalidRegister :=
  sraiHandler_invalidRegister s h

/-- If pre-dispatch selects SRAI, then the handler family with SRAI installed
steps through `sraiHandler`. -/
theorem stepWithSraiHandler
    (handlers : HandlerFamily) (s : State)
    (h : dispatchCase s = .handler .srai) :
    stepWithHandlers (withSraiHandler handlers) s = some (sraiHandler s) := by
  simpa using stepWithHandlers_handler (withSraiHandler handlers) s .srai h

/-! ## ADD handler -/

/-- ADD register-field validity at the concrete handler boundary. -/
def addRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s) &&
      Programmable.validRegisterByte (fieldC s)

/-- Concrete unbounded ADD handler.

This reuses `Programmable.addRegs` for the register update. Invalid register
fields get stuck before any architectural update, matching `Programmable.C`'s
ADD invalid-register edge. -/
def addHandler (s : State) : State :=
  if addRegistersValid s then
    { status := .running
      pc := Programmable.fallthroughPc s.pc
      regs := Programmable.addRegs s.regs s.mem s.pc
      mem := s.mem }
  else
    stuckState s .invalidRegister

/-- Install the concrete ADD handler into an existing handler family. -/
def withAddHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with add := addHandler }

@[simp] theorem withAddHandler_apply_add (handlers : HandlerFamily) (s : State) :
    (withAddHandler handlers).apply .add s = addHandler s := rfl

/-- Valid-register ADD handler shape. -/
theorem addHandler_valid
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    addHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.addRegs s.regs s.mem s.pc
        mem := s.mem } := by
  simp [addHandler, addRegistersValid, hRd, hRs1, hRs2]

/-- Invalid-register ADD handler shape. -/
theorem addHandler_invalidRegister
    (s : State)
    (h : addRegistersValid s = false) :
    addHandler s = stuckState s .invalidRegister := by
  simp [addHandler, h]

/-- Concrete ADD valid-register handler has the same control result as the
authoritative ADD transition. -/
theorem addHandler_valid_control
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    (addHandler s).status =
      (Programmable.addTransition.nextConfig (toConfig s)).control := by
  cases s
  simp [addHandler_valid, hRd, hRs1, hRs2, toConfig, SymbolicTransition.nextConfig,
    Programmable.addTransition]

/-- Concrete ADD valid-register handler advances to the same fallthrough pc as
the authoritative ADD transition. -/
theorem addHandler_valid_pc
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    (addHandler s).pc = Programmable.fallthroughPc s.pc := by
  simp [addHandler_valid, hRd, hRs1, hRs2]

/-- Concrete ADD valid-register handler reuses the authoritative register update. -/
theorem addHandler_valid_regs
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    (addHandler s).regs = Programmable.addRegs s.regs s.mem s.pc := by
  simp [addHandler_valid, hRd, hRs1, hRs2]

/-- Concrete ADD valid-register handler preserves memory, matching the
authoritative ADD frame theorem. -/
theorem addHandler_valid_mem
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    (addHandler s).mem = s.mem := by
  simp [addHandler_valid, hRd, hRs1, hRs2]

/-- Handler-kind selection for ADD is equivalent to the raw ADD opcode in the
current opcode table. -/
theorem handlerKindOfOpcode_add
    {op : Programmable.Byte}
    (h : handlerKindOfOpcode? op = some HandlerKind.add) :
    op = Programmable.addOpcode := by
  simpa [HandlerKind.opcode] using (handlerKindOfOpcode_sound h).symm

/-- For a well-formed ADD entry state, the authoritative ADD edge denotes its own
next configuration. The concrete handler above uses the same `fallthroughPc`,
`addRegs`, and memory frame helpers as that edge. -/
theorem add_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.addOpcode)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    Programmable.addTransition.denotes (toConfig s)
      (Programmable.addTransition.nextConfig (toConfig s)) := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      exact Programmable.add_step_denotes pc regs mem hAlign hOp hRd hRs1 hRs2

/-- Handler-entry form of `add_authority_denotes`. -/
theorem add_authority_denotes_of_entry
    (s : State)
    (hEntry : HandlerEntryCondition .add s)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    Programmable.addTransition.denotes (toConfig s)
      (Programmable.addTransition.nextConfig (toConfig s)) := by
  rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
  exact add_authority_denotes s hStatus hAlign (handlerKindOfOpcode_add hKind) hRd hRs1 hRs2

/-- Concrete ADD invalid-register handler has the same control result as the
authoritative invalid-register ADD transition. -/
theorem addHandler_invalidRegister_control
    (s : State)
    (h : addRegistersValid s = false) :
    (addHandler s).status =
      (Programmable.addInvalidRegisterTransition.nextConfig (toConfig s)).control := by
  cases s
  simp [addHandler_invalidRegister, h, stuckState, withStatus, toConfig,
    SymbolicTransition.nextConfig, Programmable.addInvalidRegisterTransition]

/-- Concrete ADD invalid-register handler preserves pc/registers/memory before
getting stuck, matching `Programmable.invalid_register_stuck_add`. -/
theorem addHandler_invalidRegister_shape
    (s : State)
    (h : addRegistersValid s = false) :
    addHandler s = stuckState s .invalidRegister :=
  addHandler_invalidRegister s h

/-- If pre-dispatch selects ADD, then the handler family with ADD installed
steps through `addHandler`. -/
theorem stepWithAddHandler
    (handlers : HandlerFamily) (s : State)
    (h : dispatchCase s = .handler .add) :
    stepWithHandlers (withAddHandler handlers) s = some (addHandler s) := by
  simpa using stepWithHandlers_handler (withAddHandler handlers) s .add h

/-- ADD's x0 destination behavior is inherited from the authoritative helper. -/
theorem addHandler_x0_destination_ignored
    (s : State)
    (hRd : Programmable.addRd s.mem s.pc = Programmable.x0)
    (hRdValid : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1Valid : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2Valid : Programmable.validRegisterByte (fieldC s) = true) :
    (addHandler s).regs = s.regs := by
  rw [addHandler_valid_regs s hRdValid hRs1Valid hRs2Valid]
  exact Programmable.add_x0_destination_ignored s.pc s.regs s.mem hRd

/-! ## MUL handler -/

/-- MUL register-field validity at the concrete handler boundary. -/
def mulRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s) &&
      Programmable.validRegisterByte (fieldC s)

/-- Concrete unbounded MUL handler. -/
def mulHandler (s : State) : State :=
  if mulRegistersValid s then
    { status := .running
      pc := Programmable.fallthroughPc s.pc
      regs := Programmable.mulRegs s.regs s.mem s.pc
      mem := s.mem }
  else
    stuckState s .invalidRegister

/-- Install the concrete MUL handler into an existing handler family. -/
def withMulHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with mul := mulHandler }

@[simp] theorem withMulHandler_apply_mul (handlers : HandlerFamily) (s : State) :
    (withMulHandler handlers).apply .mul s = mulHandler s := rfl

/-- Valid-register MUL handler shape. -/
theorem mulHandler_valid
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    mulHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := Programmable.mulRegs s.regs s.mem s.pc
        mem := s.mem } := by
  simp [mulHandler, mulRegistersValid, hRd, hRs1, hRs2]

/-- Invalid-register MUL handler shape. -/
theorem mulHandler_invalidRegister
    (s : State)
    (h : mulRegistersValid s = false) :
    mulHandler s = stuckState s .invalidRegister := by
  simp [mulHandler, h]

theorem mulHandler_valid_pc
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    (mulHandler s).pc = Programmable.fallthroughPc s.pc := by
  simp [mulHandler_valid, hRd, hRs1, hRs2]

theorem mulHandler_valid_regs
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    (mulHandler s).regs = Programmable.mulRegs s.regs s.mem s.pc := by
  simp [mulHandler_valid, hRd, hRs1, hRs2]

theorem mulHandler_valid_mem
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    (mulHandler s).mem = s.mem := by
  simp [mulHandler_valid, hRd, hRs1, hRs2]

/-- Handler-kind selection for MUL is equivalent to the raw MUL opcode. -/
theorem handlerKindOfOpcode_mul
    {op : Programmable.Byte}
    (h : handlerKindOfOpcode? op = some HandlerKind.mul) :
    op = Programmable.mulOpcode := by
  simpa [HandlerKind.opcode] using (handlerKindOfOpcode_sound h).symm

/-- For a well-formed MUL entry state, the authoritative MUL edge denotes its own next configuration. -/
theorem mul_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.mulOpcode)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    Programmable.mulTransition.denotes (toConfig s)
      (Programmable.mulTransition.nextConfig (toConfig s)) := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      exact Programmable.mul_step_denotes pc regs mem hAlign hOp hRd hRs1 hRs2

/-- Handler-entry form of `mul_authority_denotes`. -/
theorem mul_authority_denotes_of_entry
    (s : State)
    (hEntry : HandlerEntryCondition .mul s)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    Programmable.mulTransition.denotes (toConfig s)
      (Programmable.mulTransition.nextConfig (toConfig s)) := by
  rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
  exact mul_authority_denotes s hStatus hAlign (handlerKindOfOpcode_mul hKind) hRd hRs1 hRs2

/-- Concrete MUL invalid-register handler has the same control result as the authoritative edge. -/
theorem mulHandler_invalidRegister_shape
    (s : State)
    (h : mulRegistersValid s = false) :
    mulHandler s = stuckState s .invalidRegister :=
  mulHandler_invalidRegister s h

/-- If pre-dispatch selects MUL, then the handler family with MUL installed steps through `mulHandler`. -/
theorem stepWithMulHandler
    (handlers : HandlerFamily) (s : State)
    (h : dispatchCase s = .handler .mul) :
    stepWithHandlers (withMulHandler handlers) s = some (mulHandler s) := by
  simpa using stepWithHandlers_handler (withMulHandler handlers) s .mul h

/-- MUL's x0 destination behavior is inherited from the authoritative helper. -/
theorem mulHandler_x0_destination_ignored
    (s : State)
    (hRd : Programmable.mulRd s.mem s.pc = Programmable.x0)
    (hRdValid : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1Valid : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2Valid : Programmable.validRegisterByte (fieldC s) = true) :
    (mulHandler s).regs = s.regs := by
  rw [mulHandler_valid_regs s hRdValid hRs1Valid hRs2Valid]
  exact Programmable.mul_x0_destination_ignored s.pc s.regs s.mem hRd


/-! ## BEQ handler -/

/-- BEQ register-field validity at the concrete handler boundary. -/
def beqRegistersValid (s : State) : Bool :=
  Programmable.validRegisterByte (fieldA s) &&
    Programmable.validRegisterByte (fieldB s)

/-- Concrete unbounded BEQ handler.

Valid BEQ preserves registers and memory. Equal operands branch to the
pc-relative target when that target is aligned, or get stuck with
`misalignedTarget` before architectural update when the target is misaligned.
Unequal operands fall through; target alignment is irrelevant in that branch.
Invalid register fields get stuck before any architectural update, matching
`Programmable.C`'s BEQ invalid-register edge. -/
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

/-- Install the concrete BEQ handler into an existing handler family. -/
def withBeqHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with beq := beqHandler }

@[simp] theorem withBeqHandler_apply_beq (handlers : HandlerFamily) (s : State) :
    (withBeqHandler handlers).apply .beq s = beqHandler s := rfl

/-- Valid-register taken/aligned BEQ handler shape. -/
theorem beqHandler_taken_aligned
    (s : State)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = true)
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = true) :
    beqHandler s =
      { status := .running
        pc := Programmable.beqTarget s.mem s.pc
        regs := s.regs
        mem := s.mem } := by
  simp [beqHandler, beqRegistersValid, hRs1, hRs2, hTaken, hTarget]

/-- Valid-register taken/misaligned-target BEQ handler shape. -/
theorem beqHandler_taken_misalignedTarget
    (s : State)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = true)
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = false) :
    beqHandler s = stuckState s .misalignedTarget := by
  simp [beqHandler, beqRegistersValid, hRs1, hRs2, hTaken, hTarget]

/-- Valid-register not-taken BEQ handler shape. -/
theorem beqHandler_not_taken
    (s : State)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = false) :
    beqHandler s =
      { status := .running
        pc := Programmable.fallthroughPc s.pc
        regs := s.regs
        mem := s.mem } := by
  simp [beqHandler, beqRegistersValid, hRs1, hRs2, hTaken]

/-- Invalid-register BEQ handler shape. -/
theorem beqHandler_invalidRegister
    (s : State)
    (h : beqRegistersValid s = false) :
    beqHandler s = stuckState s .invalidRegister := by
  simp [beqHandler, h]


/-- The executable BEQ taken test agrees with equality of source operands. -/
theorem beqTaken_true_iff (s : State) :
    Programmable.beqTaken s.regs s.mem s.pc = true ↔
      Programmable.readReg s.regs (Programmable.beqRs1 s.mem s.pc) =
        Programmable.readReg s.regs (Programmable.beqRs2 s.mem s.pc) := by
  simp [Programmable.beqTaken]

/-- The executable BEQ not-taken test agrees with inequality of source operands. -/
theorem beqTaken_false_iff (s : State) :
    Programmable.beqTaken s.regs s.mem s.pc = false ↔
      Programmable.readReg s.regs (Programmable.beqRs1 s.mem s.pc) ≠
        Programmable.readReg s.regs (Programmable.beqRs2 s.mem s.pc) := by
  simp [Programmable.beqTaken]

/-- Handler-kind selection for BEQ is equivalent to the raw BEQ opcode in the
current opcode table. -/
theorem handlerKindOfOpcode_beq
    {op : Programmable.Byte}
    (h : handlerKindOfOpcode? op = some HandlerKind.beq) :
    op = Programmable.beqOpcode := by
  simpa [HandlerKind.opcode] using (handlerKindOfOpcode_sound h).symm

/-- For a well-formed aligned taken BEQ with aligned target, the authoritative
BEQ taken edge denotes its own next configuration. -/
theorem beq_taken_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.beqOpcode)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hEq : Programmable.readReg s.regs (Programmable.beqRs1 s.mem s.pc) =
      Programmable.readReg s.regs (Programmable.beqRs2 s.mem s.pc))
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = true) :
    Programmable.beqTakenTransition.denotes (toConfig s)
      (Programmable.beqTakenTransition.nextConfig (toConfig s)) := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      exact Programmable.beq_taken_step_denotes pc regs mem hAlign hOp hRs1 hRs2 hEq hTarget

/-- Handler-entry form of `beq_taken_authority_denotes`. -/
theorem beq_taken_authority_denotes_of_entry
    (s : State)
    (hEntry : HandlerEntryCondition .beq s)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hEq : Programmable.readReg s.regs (Programmable.beqRs1 s.mem s.pc) =
      Programmable.readReg s.regs (Programmable.beqRs2 s.mem s.pc))
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = true) :
    Programmable.beqTakenTransition.denotes (toConfig s)
      (Programmable.beqTakenTransition.nextConfig (toConfig s)) := by
  rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
  exact beq_taken_authority_denotes s hStatus hAlign (handlerKindOfOpcode_beq hKind)
    hRs1 hRs2 hEq hTarget

/-- For a well-formed aligned BEQ with unequal operands, the authoritative
not-taken edge denotes its own next configuration. -/
theorem beq_not_taken_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.beqOpcode)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hNe : Programmable.readReg s.regs (Programmable.beqRs1 s.mem s.pc) ≠
      Programmable.readReg s.regs (Programmable.beqRs2 s.mem s.pc)) :
    Programmable.beqNotTakenTransition.denotes (toConfig s)
      (Programmable.beqNotTakenTransition.nextConfig (toConfig s)) := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      exact Programmable.beq_not_taken_step_denotes pc regs mem hAlign hOp hRs1 hRs2 hNe

/-- Handler-entry form of `beq_not_taken_authority_denotes`. -/
theorem beq_not_taken_authority_denotes_of_entry
    (s : State)
    (hEntry : HandlerEntryCondition .beq s)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hNe : Programmable.readReg s.regs (Programmable.beqRs1 s.mem s.pc) ≠
      Programmable.readReg s.regs (Programmable.beqRs2 s.mem s.pc)) :
    Programmable.beqNotTakenTransition.denotes (toConfig s)
      (Programmable.beqNotTakenTransition.nextConfig (toConfig s)) := by
  rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
  exact beq_not_taken_authority_denotes s hStatus hAlign (handlerKindOfOpcode_beq hKind)
    hRs1 hRs2 hNe

/-- For a well-formed aligned taken BEQ with misaligned target, the authoritative
misaligned-target edge denotes its own next configuration. -/
theorem beq_misaligned_target_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.beqOpcode)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hEq : Programmable.readReg s.regs (Programmable.beqRs1 s.mem s.pc) =
      Programmable.readReg s.regs (Programmable.beqRs2 s.mem s.pc))
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = false) :
    Programmable.beqMisalignedTargetTransition.denotes (toConfig s)
      (Programmable.beqMisalignedTargetTransition.nextConfig (toConfig s)) := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      exact Programmable.beq_misaligned_target_step_denotes pc regs mem hAlign hOp hRs1 hRs2 hEq hTarget

/-- Handler-entry form of `beq_misaligned_target_authority_denotes`. -/
theorem beq_misaligned_target_authority_denotes_of_entry
    (s : State)
    (hEntry : HandlerEntryCondition .beq s)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hEq : Programmable.readReg s.regs (Programmable.beqRs1 s.mem s.pc) =
      Programmable.readReg s.regs (Programmable.beqRs2 s.mem s.pc))
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = false) :
    Programmable.beqMisalignedTargetTransition.denotes (toConfig s)
      (Programmable.beqMisalignedTargetTransition.nextConfig (toConfig s)) := by
  rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
  exact beq_misaligned_target_authority_denotes s hStatus hAlign
    (handlerKindOfOpcode_beq hKind) hRs1 hRs2 hEq hTarget

/-- Concrete BEQ invalid-register handler has the same control result as the
authoritative invalid-register BEQ transition. -/
theorem beqHandler_invalidRegister_control
    (s : State)
    (h : beqRegistersValid s = false) :
    (beqHandler s).status =
      (Programmable.beqInvalidRegisterTransition.nextConfig (toConfig s)).control := by
  cases s
  simp [beqHandler_invalidRegister, h, stuckState, withStatus, toConfig,
    SymbolicTransition.nextConfig, Programmable.beqInvalidRegisterTransition]

/-- Concrete BEQ invalid-register handler preserves pc/registers/memory before
getting stuck, matching `Programmable.invalid_register_stuck_beq`. -/
theorem beqHandler_invalidRegister_shape
    (s : State)
    (h : beqRegistersValid s = false) :
    beqHandler s = stuckState s .invalidRegister :=
  beqHandler_invalidRegister s h

/-- If pre-dispatch selects BEQ, then the handler family with BEQ installed
steps through `beqHandler`. -/
theorem stepWithBeqHandler
    (handlers : HandlerFamily) (s : State)
    (h : dispatchCase s = .handler .beq) :
    stepWithHandlers (withBeqHandler handlers) s = some (beqHandler s) := by
  simpa using stepWithHandlers_handler (withBeqHandler handlers) s .beq h


/-! ## GOTO handler -/

/-- Concrete unbounded GOTO handler.

GOTO has no register fields. It computes the signed 24-bit pc-relative target,
jumps when the target is aligned, and otherwise gets stuck with
`misalignedTarget`, matching `Programmable.C`'s GOTO edges. -/
def gotoHandler (s : State) : State :=
  if Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) then
    { status := .running
      pc := Programmable.gotoTarget s.mem s.pc
      regs := s.regs
      mem := s.mem }
  else
    stuckState s .misalignedTarget

/-- Install the concrete GOTO handler into an existing handler family. -/
def withGotoHandler (handlers : HandlerFamily) : HandlerFamily :=
  { handlers with goto := gotoHandler }

@[simp] theorem withGotoHandler_apply_goto (handlers : HandlerFamily) (s : State) :
    (withGotoHandler handlers).apply .goto s = gotoHandler s := rfl

/-- Aligned-target GOTO handler shape. -/
theorem gotoHandler_aligned
    (s : State)
    (hTarget : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) = true) :
    gotoHandler s =
      { status := .running
        pc := Programmable.gotoTarget s.mem s.pc
        regs := s.regs
        mem := s.mem } := by
  simp [gotoHandler, hTarget]

/-- Misaligned-target GOTO handler shape. -/
theorem gotoHandler_misalignedTarget
    (s : State)
    (hTarget : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) = false) :
    gotoHandler s = stuckState s .misalignedTarget := by
  simp [gotoHandler, hTarget]

/-- Handler-kind selection for GOTO is equivalent to the raw GOTO opcode in the
current opcode table. -/
theorem handlerKindOfOpcode_goto
    {op : Programmable.Byte}
    (h : handlerKindOfOpcode? op = some HandlerKind.goto) :
    op = Programmable.gotoOpcode := by
  simpa [HandlerKind.opcode] using (handlerKindOfOpcode_sound h).symm

/-- For a well-formed aligned GOTO with aligned target, the authoritative GOTO
edge denotes its own next configuration. -/
theorem goto_aligned_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.gotoOpcode)
    (hTarget : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) = true) :
    Programmable.gotoAlignedTransition.denotes (toConfig s)
      (Programmable.gotoAlignedTransition.nextConfig (toConfig s)) := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      exact Programmable.goto_aligned_step_denotes pc regs mem hAlign hOp hTarget

/-- Handler-entry form of `goto_aligned_authority_denotes`. -/
theorem goto_aligned_authority_denotes_of_entry
    (s : State)
    (hEntry : HandlerEntryCondition .goto s)
    (hTarget : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) = true) :
    Programmable.gotoAlignedTransition.denotes (toConfig s)
      (Programmable.gotoAlignedTransition.nextConfig (toConfig s)) := by
  rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
  exact goto_aligned_authority_denotes s hStatus hAlign (handlerKindOfOpcode_goto hKind) hTarget

/-- For a well-formed aligned GOTO with misaligned target, the authoritative
misaligned-target edge denotes its own next configuration. -/
theorem goto_misaligned_target_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.gotoOpcode)
    (hTarget : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) = false) :
    Programmable.gotoMisalignedTargetTransition.denotes (toConfig s)
      (Programmable.gotoMisalignedTargetTransition.nextConfig (toConfig s)) := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      exact Programmable.goto_misaligned_target_step_denotes pc regs mem hAlign hOp hTarget

/-- Handler-entry form of `goto_misaligned_target_authority_denotes`. -/
theorem goto_misaligned_target_authority_denotes_of_entry
    (s : State)
    (hEntry : HandlerEntryCondition .goto s)
    (hTarget : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) = false) :
    Programmable.gotoMisalignedTargetTransition.denotes (toConfig s)
      (Programmable.gotoMisalignedTargetTransition.nextConfig (toConfig s)) := by
  rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
  exact goto_misaligned_target_authority_denotes s hStatus hAlign
    (handlerKindOfOpcode_goto hKind) hTarget

/-- If pre-dispatch selects GOTO, then the handler family with GOTO installed
steps through `gotoHandler`. -/
theorem stepWithGotoHandler
    (handlers : HandlerFamily) (s : State)
    (h : dispatchCase s = .handler .goto) :
    stepWithHandlers (withGotoHandler handlers) s = some (gotoHandler s) := by
  simpa using stepWithHandlers_handler (withGotoHandler handlers) s .goto h


/-! ## Completed handler-family integration -/

/-- Completed concrete ordinary-opcode handler family.

This is the composition/audit point for Commits 1.4-1.8: every ordinary opcode
slot is now populated by the reviewed concrete handler for that opcode. -/
def handlers : HandlerFamily where
  addi := addiHandler
  add := addHandler
  lb := lbHandler
  sb := sbHandler
  beq := beqHandler
  goto := gotoHandler
  slli := slliHandler
  srli := srliHandler
  srai := sraiHandler
  mul := mulHandler

/-- The completed handler family is equivalent to layering the reviewed
per-opcode installers over the pre-dispatch identity family. -/
theorem handlers_eq_composed :
    handlers =
      withMulHandler
        (withSraiHandler
          (withSrliHandler
            (withSlliHandler
            (withGotoHandler
            (withBeqHandler
              (withAddHandler
                (withAddiHandler
                  (withSbHandler
                    (withLbHandler identityHandlers))))))))) := by
  rfl

@[simp] theorem handlers_apply_addi (s : State) :
    handlers.apply .addi s = addiHandler s := rfl

@[simp] theorem handlers_apply_add (s : State) :
    handlers.apply .add s = addHandler s := rfl

@[simp] theorem handlers_apply_lb (s : State) :
    handlers.apply .lb s = lbHandler s := rfl

@[simp] theorem handlers_apply_sb (s : State) :
    handlers.apply .sb s = sbHandler s := rfl

@[simp] theorem handlers_apply_beq (s : State) :
    handlers.apply .beq s = beqHandler s := rfl

@[simp] theorem handlers_apply_goto (s : State) :
    handlers.apply .goto s = gotoHandler s := rfl

@[simp] theorem handlers_apply_slli (s : State) :
    handlers.apply .slli s = slliHandler s := rfl

@[simp] theorem handlers_apply_srli (s : State) :
    handlers.apply .srli s = srliHandler s := rfl

@[simp] theorem handlers_apply_srai (s : State) :
    handlers.apply .srai s = sraiHandler s := rfl

@[simp] theorem handlers_apply_mul (s : State) :
    handlers.apply .mul s = mulHandler s := rfl

/-- Final unbounded concrete executable step for programmable TinyMemory.

Commit 1.9 only assembles the reviewed handlers behind the already-reviewed
pre-dispatch layer. The proof that this step corresponds to `Programmable.C`
lands in Commit 1.10. -/
def step : StepFn := stepWithHandlers handlers

/-- Public relational view of `step`. -/
abbrev Step : State → State → Prop := StepOf step

/-- Public terminal/non-step view of `step`. -/
abbrev Terminal : State → Prop := TerminalOf step

/-- `step` is definitionally the reviewed pre-dispatch step with the completed
handler family installed. -/
theorem step_eq_stepWithHandlers :
    step = stepWithHandlers handlers := rfl

/-- The completed concrete step returns `none` exactly for already-terminal inputs. -/
theorem step_terminal_iff (s : State) :
    Terminal s ↔ terminal s = true :=
  stepWithHandlers_terminal_iff handlers s

/-- Equivalent raw `Option` form of `step_terminal_iff`. -/
theorem step_none_iff_terminal (s : State) :
    step s = none ↔ terminal s = true :=
  step_terminal_iff s

/-- The completed concrete step handles malformed fetch addresses through the
reviewed pre-dispatch stuck transition. -/
theorem step_misaligned
    (s : State)
    (h : dispatchCase s = .misalignedPc) :
    step s = some (stuckState s .misalignedPc) :=
  stepWithHandlers_misaligned handlers s h

/-- The completed concrete step handles invalid opcodes through the reviewed
pre-dispatch stuck transition. -/
theorem step_invalidOpcode
    (s : State)
    (h : dispatchCase s = .invalidOpcode) :
    step s = some (stuckState s .invalidOpcode) :=
  stepWithHandlers_invalidOpcode handlers s h

/-- The completed concrete step handles HALT through the reviewed pre-dispatch
halt transition. -/
theorem step_halt
    (s : State)
    (h : dispatchCase s = .halt) :
    step s = some (haltedState s) :=
  stepWithHandlers_halt handlers s h

/-- The completed concrete step delegates ADDI to the reviewed ADDI handler. -/
theorem step_addi
    (s : State)
    (h : dispatchCase s = .handler .addi) :
    step s = some (addiHandler s) := by
  simpa [step] using stepWithHandlers_handler handlers s .addi h

/-- The completed concrete step delegates ADD to the reviewed ADD handler. -/
theorem step_add
    (s : State)
    (h : dispatchCase s = .handler .add) :
    step s = some (addHandler s) := by
  simpa [step] using stepWithHandlers_handler handlers s .add h

/-- The completed concrete step delegates LB to the reviewed LB handler. -/
theorem step_lb
    (s : State)
    (h : dispatchCase s = .handler .lb) :
    step s = some (lbHandler s) := by
  simpa [step] using stepWithHandlers_handler handlers s .lb h

/-- The completed concrete step delegates SB to the reviewed SB handler. -/
theorem step_sb
    (s : State)
    (h : dispatchCase s = .handler .sb) :
    step s = some (sbHandler s) := by
  simpa [step] using stepWithHandlers_handler handlers s .sb h

/-- The completed concrete step delegates BEQ to the reviewed BEQ handler. -/
theorem step_beq
    (s : State)
    (h : dispatchCase s = .handler .beq) :
    step s = some (beqHandler s) := by
  simpa [step] using stepWithHandlers_handler handlers s .beq h

/-- The completed concrete step delegates GOTO to the reviewed GOTO handler. -/
theorem step_goto
    (s : State)
    (h : dispatchCase s = .handler .goto) :
    step s = some (gotoHandler s) := by
  simpa [step] using stepWithHandlers_handler handlers s .goto h

/-- The completed concrete step delegates SLLI to the reviewed SLLI handler. -/
theorem step_slli
    (s : State)
    (h : dispatchCase s = .handler .slli) :
    step s = some (slliHandler s) := by
  simpa [step] using stepWithHandlers_handler handlers s .slli h

/-- The completed concrete step delegates SRLI to the reviewed SRLI handler. -/
theorem step_srli
    (s : State)
    (h : dispatchCase s = .handler .srli) :
    step s = some (srliHandler s) := by
  simpa [step] using stepWithHandlers_handler handlers s .srli h

/-- The completed concrete step delegates SRAI to the reviewed SRAI handler. -/
theorem step_srai
    (s : State)
    (h : dispatchCase s = .handler .srai) :
    step s = some (sraiHandler s) := by
  simpa [step] using stepWithHandlers_handler handlers s .srai h


theorem step_mul
    (s : State)
    (h : dispatchCase s = .handler .mul) :
    step s = some (mulHandler s) := by
  simpa [step] using stepWithHandlers_handler handlers s .mul h


/-! ## Config and expression bridge helpers for the 1.10 bridge -/

/-- Fieldwise extensionality for concrete states. -/
theorem state_ext {s t : State}
    (hstatus : s.status = t.status) (hpc : s.pc = t.pc)
    (hregs : s.regs = t.regs) (hmem : s.mem = t.mem) :
    s = t := by
  cases s with
  | mk status pc regs mem =>
      cases t with
      | mk status' pc' regs' mem' =>
          simp at hstatus hpc hregs hmem
          subst status'
          subst pc'
          subst regs'
          subst mem'
          rfl

/-- Symbolic pc projection evaluates to the concrete pc. -/
theorem eval_pcExpr (pc : Programmable.Addr)
    (regs : Programmable.Regs) (mem : Programmable.Mem) :
    Eval.eval (Programmable.env pc regs mem) Programmable.pcExpr = pc := rfl

/-- Symbolic register-file projection evaluates to the concrete register file. -/
theorem eval_regsExpr (pc : Programmable.Addr)
    (regs : Programmable.Regs) (mem : Programmable.Mem) :
    Eval.eval (Programmable.env pc regs mem) Programmable.regsExpr = regs := rfl

/-- Symbolic memory projection evaluates to the concrete memory. -/
theorem eval_memExpr (pc : Programmable.Addr)
    (regs : Programmable.Regs) (mem : Programmable.Mem) :
    Eval.eval (Programmable.env pc regs mem) Programmable.memExpr = mem := rfl

/-- Symbolic fallthrough expression evaluates to the concrete fallthrough helper. -/
theorem eval_fallthroughPcExpr (pc : Programmable.Addr)
    (regs : Programmable.Regs) (mem : Programmable.Mem) :
    Eval.eval (Programmable.env pc regs mem) Programmable.fallthroughPcExpr =
      Programmable.fallthroughPc pc := by
  rfl

/-- Symbolic ADDI register update evaluates to the concrete ADDI register helper. -/
theorem eval_addiRegsExpr (pc : Programmable.Addr)
    (regs : Programmable.Regs) (mem : Programmable.Mem) :
    Eval.eval (Programmable.env pc regs mem) Programmable.addiRegsExpr =
      Programmable.addiRegs regs mem pc := by
  simp [Programmable.addiRegsExpr, Programmable.addiValueExpr, Programmable.writeRegExpr,
    Programmable.readRegExpr, Programmable.addiRdExpr, Programmable.addiRs1Expr,
    Programmable.regIndexFromByteExpr, Programmable.fieldAExpr, Programmable.fieldBExpr,
    Programmable.fieldCExpr, Programmable.byteAtPcExpr, Programmable.pcFieldAddrExpr,
    Programmable.sext8to32Expr, Programmable.memExpr, Programmable.regsExpr,
    Programmable.pcExpr, Programmable.env, Programmable.addiRegs, Programmable.addiValue,
    Programmable.addiRd, Programmable.addiRs1, Programmable.readReg, Programmable.writeReg,
    Programmable.fieldA, Programmable.fieldB, Programmable.fieldC, Programmable.pcFieldAddr,
    Eval.eval, Eval.BvBinOp.apply, Eval.memLoad]
  rfl

/-- Symbolic ADD register update evaluates to the concrete ADD register helper. -/
theorem eval_addRegsExpr (pc : Programmable.Addr)
    (regs : Programmable.Regs) (mem : Programmable.Mem) :
    Eval.eval (Programmable.env pc regs mem) Programmable.addRegsExpr =
      Programmable.addRegs regs mem pc := by
  simp [Programmable.addRegsExpr, Programmable.addValueExpr, Programmable.writeRegExpr,
    Programmable.readRegExpr, Programmable.addRdExpr, Programmable.addRs1Expr,
    Programmable.addRs2Expr, Programmable.regIndexFromByteExpr, Programmable.fieldAExpr,
    Programmable.fieldBExpr, Programmable.fieldCExpr, Programmable.byteAtPcExpr,
    Programmable.pcFieldAddrExpr, Programmable.memExpr, Programmable.regsExpr,
    Programmable.pcExpr, Programmable.env, Programmable.addRegs, Programmable.addValue,
    Programmable.addRd, Programmable.addRs1, Programmable.addRs2, Programmable.readReg,
    Programmable.writeReg, Programmable.fieldA, Programmable.fieldB, Programmable.fieldC,
    Programmable.pcFieldAddr, Eval.eval, Eval.BvBinOp.apply, Eval.memLoad]
  rfl

/-- Symbolic MUL register update evaluates to the concrete MUL register helper. -/
theorem eval_mulRegsExpr (pc : Programmable.Addr)
    (regs : Programmable.Regs) (mem : Programmable.Mem) :
    Eval.eval (Programmable.env pc regs mem) Programmable.mulRegsExpr =
      Programmable.mulRegs regs mem pc := by
  simp [Programmable.mulRegsExpr, Programmable.mulValueExpr, Programmable.writeRegExpr,
    Programmable.readRegExpr, Programmable.mulRdExpr, Programmable.mulRs1Expr,
    Programmable.mulRs2Expr, Programmable.regIndexFromByteExpr, Programmable.fieldAExpr,
    Programmable.fieldBExpr, Programmable.fieldCExpr, Programmable.byteAtPcExpr,
    Programmable.pcFieldAddrExpr, Programmable.memExpr, Programmable.regsExpr,
    Programmable.pcExpr, Programmable.env, Programmable.mulRegs, Programmable.mulValue,
    Programmable.mulRd, Programmable.mulRs1, Programmable.mulRs2, Programmable.readReg,
    Programmable.writeReg, Programmable.fieldA, Programmable.fieldB, Programmable.fieldC,
    Programmable.pcFieldAddr, Eval.eval, Eval.BvBinOp.apply, Eval.memLoad]
  rfl

/-- Symbolic LB register update evaluates to the concrete LB register helper. -/
theorem eval_lbRegsExpr (pc : Programmable.Addr)
    (regs : Programmable.Regs) (mem : Programmable.Mem) :
    Eval.eval (Programmable.env pc regs mem) Programmable.lbRegsExpr =
      Programmable.lbRegs regs mem pc := by
  simp [Programmable.lbRegsExpr, Programmable.lbValueExpr, Programmable.lbAddrExpr,
    Programmable.writeRegExpr, Programmable.readRegExpr, Programmable.lbRdExpr,
    Programmable.lbRs1Expr, Programmable.regIndexFromByteExpr, Programmable.fieldAExpr,
    Programmable.fieldBExpr, Programmable.fieldCExpr, Programmable.byteAtPcExpr,
    Programmable.pcFieldAddrExpr, Programmable.sext8to32Expr,
    Programmable.zeroExtend8to32Expr, Programmable.memExpr, Programmable.regsExpr,
    Programmable.pcExpr, Programmable.env, Programmable.lbRegs, Programmable.lbValue,
    Programmable.lbAddr, Programmable.lbRd, Programmable.lbRs1, Programmable.readReg,
    Programmable.writeReg, Programmable.fieldA, Programmable.fieldB, Programmable.fieldC,
    Programmable.pcFieldAddr, Eval.eval, Eval.BvBinOp.apply, Eval.memLoad]
  rfl

/-- Symbolic SB memory update evaluates to the concrete SB memory helper. -/
theorem eval_sbMemExpr (pc : Programmable.Addr)
    (regs : Programmable.Regs) (mem : Programmable.Mem) :
    Eval.eval (Programmable.env pc regs mem) Programmable.sbMemExpr =
      Programmable.sbMem regs mem pc := by
  simp [Programmable.sbMemExpr, Programmable.sbByteExpr, Programmable.sbAddrExpr,
    Programmable.low8Expr, Programmable.readRegExpr, Programmable.sbRs2Expr,
    Programmable.sbRs1Expr, Programmable.regIndexFromByteExpr, Programmable.fieldAExpr,
    Programmable.fieldBExpr, Programmable.fieldCExpr, Programmable.byteAtPcExpr,
    Programmable.pcFieldAddrExpr, Programmable.sext8to32Expr, Programmable.memExpr,
    Programmable.regsExpr, Programmable.pcExpr, Programmable.env, Programmable.sbMem,
    Programmable.sbByte, Programmable.sbAddr, Programmable.sbRs2, Programmable.sbRs1,
    Programmable.readReg, Programmable.fieldA, Programmable.fieldB, Programmable.fieldC,
    Programmable.pcFieldAddr, Programmable.low8, Eval.eval, Eval.BvBinOp.apply,
    Eval.memLoad]
  rfl

/-- Symbolic BEQ target expression evaluates to the concrete BEQ target helper. -/
theorem eval_beqTargetExpr (pc : Programmable.Addr)
    (regs : Programmable.Regs) (mem : Programmable.Mem) :
    Eval.eval (Programmable.env pc regs mem) Programmable.beqTargetExpr =
      Programmable.beqTarget mem pc := by
  simp [Programmable.beqTargetExpr, Programmable.fieldCExpr, Programmable.byteAtPcExpr,
    Programmable.pcFieldAddrExpr, Programmable.sext8to32Expr, Programmable.memExpr,
    Programmable.pcExpr, Programmable.env, Programmable.beqTarget, Programmable.fieldC,
    Programmable.pcFieldAddr, Eval.eval, Eval.BvBinOp.apply, Eval.memLoad]
  rfl

/-- Symbolic GOTO target expression evaluates to the concrete GOTO target helper. -/
theorem eval_gotoTargetExpr (pc : Programmable.Addr)
    (regs : Programmable.Regs) (mem : Programmable.Mem) :
    Eval.eval (Programmable.env pc regs mem) Programmable.gotoTargetExpr =
      Programmable.gotoTarget mem pc := by
  simp [Programmable.gotoTargetExpr, Programmable.gotoPayloadExpr, Programmable.pack24Expr,
    Programmable.sext24to32Expr, Programmable.fieldAExpr, Programmable.fieldBExpr,
    Programmable.fieldCExpr, Programmable.byteAtPcExpr, Programmable.pcFieldAddrExpr,
    Programmable.memExpr, Programmable.pcExpr, Programmable.env, Programmable.gotoTarget,
    Programmable.gotoPayload, Programmable.pack24, Programmable.sext24to32,
    Programmable.fieldA, Programmable.fieldB, Programmable.fieldC, Programmable.pcFieldAddr,
    Eval.eval, Eval.BvBinOp.apply, Eval.memLoad]
  rfl


/-! ## Endpoint and transition-membership helpers for the 1.10 bridge -/

/-- ADDI valid handler endpoint matches the authoritative symbolic update. -/
theorem addiHandler_valid_endpoint
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    ofConfig (Programmable.addiTransition.nextConfig (toConfig s)) = addiHandler s := by
  cases s with
  | mk status pc regs mem =>
      apply state_ext
      · simp [ofConfig, addiHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.addiTransition]
      · simp only [ofConfig, addiHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.addiTransition, Programmable.addiLabel,
          Programmable.addiUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.fallthroughPcExpr =
          Programmable.fallthroughPc pc
        exact eval_fallthroughPcExpr pc regs mem
      · simp only [ofConfig, addiHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.addiTransition, Programmable.addiLabel,
          Programmable.addiUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.addiRegsExpr =
          Programmable.addiRegs regs mem pc
        exact eval_addiRegsExpr pc regs mem
      · simp only [ofConfig, addiHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.addiTransition, Programmable.addiLabel,
          Programmable.addiUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.memExpr = mem
        exact eval_memExpr pc regs mem

/-- ADD valid handler endpoint matches the authoritative symbolic update. -/
theorem addHandler_valid_endpoint
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    ofConfig (Programmable.addTransition.nextConfig (toConfig s)) = addHandler s := by
  cases s with
  | mk status pc regs mem =>
      apply state_ext
      · simp [ofConfig, addHandler_valid, hRd, hRs1, hRs2, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.addTransition]
      · simp only [ofConfig, addHandler_valid, hRd, hRs1, hRs2, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.addTransition, Programmable.addLabel,
          Programmable.addUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.fallthroughPcExpr =
          Programmable.fallthroughPc pc
        exact eval_fallthroughPcExpr pc regs mem
      · simp only [ofConfig, addHandler_valid, hRd, hRs1, hRs2, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.addTransition, Programmable.addLabel,
          Programmable.addUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.addRegsExpr =
          Programmable.addRegs regs mem pc
        exact eval_addRegsExpr pc regs mem
      · simp only [ofConfig, addHandler_valid, hRd, hRs1, hRs2, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.addTransition, Programmable.addLabel,
          Programmable.addUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.memExpr = mem
        exact eval_memExpr pc regs mem

/-- MUL valid handler endpoint matches the authoritative symbolic update. -/
theorem mulHandler_valid_endpoint
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    ofConfig (Programmable.mulTransition.nextConfig (toConfig s)) = mulHandler s := by
  cases s with
  | mk status pc regs mem =>
      apply state_ext
      · simp [ofConfig, mulHandler_valid, hRd, hRs1, hRs2, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.mulTransition]
      · simp only [ofConfig, mulHandler_valid, hRd, hRs1, hRs2, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.mulTransition, Programmable.mulLabel,
          Programmable.mulUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.fallthroughPcExpr =
          Programmable.fallthroughPc pc
        exact eval_fallthroughPcExpr pc regs mem
      · simp only [ofConfig, mulHandler_valid, hRd, hRs1, hRs2, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.mulTransition, Programmable.mulLabel,
          Programmable.mulUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.mulRegsExpr =
          Programmable.mulRegs regs mem pc
        exact eval_mulRegsExpr pc regs mem
      · simp only [ofConfig, mulHandler_valid, hRd, hRs1, hRs2, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.mulTransition, Programmable.mulLabel,
          Programmable.mulUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.memExpr = mem
        exact eval_memExpr pc regs mem

/-- Symbolic SLLI register-update expression evaluates to the concrete SLLI update. -/
theorem eval_slliRegsExpr (pc : Programmable.Addr)
    (regs : Programmable.Regs) (mem : Programmable.Mem) :
    Eval.eval (Programmable.env pc regs mem) Programmable.slliRegsExpr =
      Programmable.slliRegs regs mem pc := by
  simp [Programmable.slliRegsExpr, Programmable.slliValueExpr,
    Programmable.slliShamt32Expr, Programmable.shamt32Expr, Programmable.shamt5Expr,
    Programmable.readRegExpr, Programmable.writeRegExpr, Programmable.slliRdExpr,
    Programmable.slliRs1Expr, Programmable.regIndexFromByteExpr, Programmable.fieldAExpr,
    Programmable.fieldBExpr, Programmable.fieldCExpr, Programmable.byteAtPcExpr,
    Programmable.pcFieldAddrExpr, Programmable.regsExpr, Programmable.memExpr,
    Programmable.pcExpr, Programmable.env, Programmable.slliRegs, Programmable.slliValue,
    Programmable.slliRd, Programmable.slliRs1, Programmable.slliShamt32, Programmable.shamt32,
    Programmable.shamt5, Programmable.fieldA, Programmable.fieldB, Programmable.fieldC,
    Programmable.pcFieldAddr, Programmable.readReg, Programmable.writeReg, Eval.eval,
    Eval.BvBinOp.apply, Eval.memLoad]
  rfl

/-- Symbolic SRLI register-update expression evaluates to the concrete SRLI update. -/
theorem eval_srliRegsExpr (pc : Programmable.Addr)
    (regs : Programmable.Regs) (mem : Programmable.Mem) :
    Eval.eval (Programmable.env pc regs mem) Programmable.srliRegsExpr =
      Programmable.srliRegs regs mem pc := by
  simp [Programmable.srliRegsExpr, Programmable.srliValueExpr,
    Programmable.srliShamt32Expr, Programmable.shamt32Expr, Programmable.shamt5Expr,
    Programmable.readRegExpr, Programmable.writeRegExpr, Programmable.srliRdExpr,
    Programmable.srliRs1Expr, Programmable.regIndexFromByteExpr, Programmable.fieldAExpr,
    Programmable.fieldBExpr, Programmable.fieldCExpr, Programmable.byteAtPcExpr,
    Programmable.pcFieldAddrExpr, Programmable.regsExpr, Programmable.memExpr,
    Programmable.pcExpr, Programmable.env, Programmable.srliRegs, Programmable.srliValue,
    Programmable.srliRd, Programmable.srliRs1, Programmable.srliShamt32, Programmable.shamt32,
    Programmable.shamt5, Programmable.fieldA, Programmable.fieldB, Programmable.fieldC,
    Programmable.pcFieldAddr, Programmable.readReg, Programmable.writeReg,
    Eval.eval, Eval.BvBinOp.apply, Eval.memLoad]
  rfl

/-- Symbolic SRAI register-update expression evaluates to the concrete SRAI update. -/
theorem eval_sraiRegsExpr (pc : Programmable.Addr)
    (regs : Programmable.Regs) (mem : Programmable.Mem) :
    Eval.eval (Programmable.env pc regs mem) Programmable.sraiRegsExpr =
      Programmable.sraiRegs regs mem pc := by
  simp [Programmable.sraiRegsExpr, Programmable.sraiValueExpr,
    Programmable.sraiShamt32Expr, Programmable.shamt32Expr, Programmable.shamt5Expr,
    Programmable.readRegExpr, Programmable.writeRegExpr, Programmable.sraiRdExpr,
    Programmable.sraiRs1Expr, Programmable.regIndexFromByteExpr, Programmable.fieldAExpr,
    Programmable.fieldBExpr, Programmable.fieldCExpr, Programmable.byteAtPcExpr,
    Programmable.pcFieldAddrExpr, Programmable.regsExpr, Programmable.memExpr,
    Programmable.pcExpr, Programmable.env, Programmable.sraiRegs, Programmable.sraiValue,
    Programmable.sraiRd, Programmable.sraiRs1, Programmable.sraiShamt32, Programmable.shamt32,
    Programmable.shamt5, Programmable.fieldA, Programmable.fieldB, Programmable.fieldC,
    Programmable.pcFieldAddr, Programmable.readReg, Programmable.writeReg,
    Programmable.wordWidth, Programmable.regIndexWidth, Programmable.addrWidth,
    Eval.eval, Eval.BvBinOp.apply, Eval.memLoad, BitVec.sshiftRight']
  rfl

/-- SLLI valid handler endpoint matches the authoritative symbolic update. -/
theorem slliHandler_valid_endpoint
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    ofConfig (Programmable.slliTransition.nextConfig (toConfig s)) = slliHandler s := by
  cases s with
  | mk status pc regs mem =>
      apply state_ext
      · simp [ofConfig, slliHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.slliTransition]
      · simp only [ofConfig, slliHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.slliTransition, Programmable.slliLabel,
          Programmable.slliUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.fallthroughPcExpr =
          Programmable.fallthroughPc pc
        exact eval_fallthroughPcExpr pc regs mem
      · simp only [ofConfig, slliHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.slliTransition, Programmable.slliLabel,
          Programmable.slliUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.slliRegsExpr =
          Programmable.slliRegs regs mem pc
        exact eval_slliRegsExpr pc regs mem
      · simp only [ofConfig, slliHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.slliTransition, Programmable.slliLabel,
          Programmable.slliUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.memExpr = mem
        exact eval_memExpr pc regs mem

/-- LB valid handler endpoint matches the authoritative symbolic update. -/
theorem lbHandler_valid_endpoint
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    ofConfig (Programmable.lbTransition.nextConfig (toConfig s)) = lbHandler s := by
  cases s with
  | mk status pc regs mem =>
      apply state_ext
      · simp [ofConfig, lbHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.lbTransition]
      · simp only [ofConfig, lbHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.lbTransition, Programmable.lbLabel,
          Programmable.lbUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.fallthroughPcExpr =
          Programmable.fallthroughPc pc
        exact eval_fallthroughPcExpr pc regs mem
      · simp only [ofConfig, lbHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.lbTransition, Programmable.lbLabel,
          Programmable.lbUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.lbRegsExpr =
          Programmable.lbRegs regs mem pc
        exact eval_lbRegsExpr pc regs mem
      · simp only [ofConfig, lbHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.lbTransition, Programmable.lbLabel,
          Programmable.lbUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.memExpr = mem
        exact eval_memExpr pc regs mem

/-- SB valid handler endpoint matches the authoritative symbolic update. -/
theorem sbHandler_valid_endpoint
    (s : State)
    (hRs2 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    ofConfig (Programmable.sbTransition.nextConfig (toConfig s)) = sbHandler s := by
  cases s with
  | mk status pc regs mem =>
      apply state_ext
      · simp [ofConfig, sbHandler_valid, hRs2, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.sbTransition]
      · simp only [ofConfig, sbHandler_valid, hRs2, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.sbTransition, Programmable.sbLabel,
          Programmable.sbUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.fallthroughPcExpr =
          Programmable.fallthroughPc pc
        exact eval_fallthroughPcExpr pc regs mem
      · simp only [ofConfig, sbHandler_valid, hRs2, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.sbTransition, Programmable.sbLabel,
          Programmable.sbUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.regsExpr = regs
        exact eval_regsExpr pc regs mem
      · simp only [ofConfig, sbHandler_valid, hRs2, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.sbTransition, Programmable.sbLabel,
          Programmable.sbUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.sbMemExpr =
          Programmable.sbMem regs mem pc
        exact eval_sbMemExpr pc regs mem

/-- BEQ taken/aligned handler endpoint matches the authoritative symbolic update. -/
theorem beqHandler_taken_aligned_endpoint
    (s : State)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = true)
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = true) :
    ofConfig (Programmable.beqTakenTransition.nextConfig (toConfig s)) = beqHandler s := by
  cases s with
  | mk status pc regs mem =>
      apply state_ext
      · simp [ofConfig, beqHandler_taken_aligned, hRs1, hRs2, hTaken, hTarget,
          toConfig, Programmable.configAt, SymbolicTransition.nextConfig,
          Programmable.beqTakenTransition]
      · simp only [ofConfig, beqHandler_taken_aligned, hRs1, hRs2, hTaken, hTarget,
          toConfig, Programmable.configAt, SymbolicTransition.nextConfig,
          Programmable.beqTakenTransition, Programmable.beqTakenLabel,
          Programmable.beqTakenUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.beqTargetExpr =
          Programmable.beqTarget mem pc
        exact eval_beqTargetExpr pc regs mem
      · simp only [ofConfig, beqHandler_taken_aligned, hRs1, hRs2, hTaken, hTarget,
          toConfig, Programmable.configAt, SymbolicTransition.nextConfig,
          Programmable.beqTakenTransition, Programmable.beqTakenLabel,
          Programmable.beqTakenUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.regsExpr = regs
        exact eval_regsExpr pc regs mem
      · simp only [ofConfig, beqHandler_taken_aligned, hRs1, hRs2, hTaken, hTarget,
          toConfig, Programmable.configAt, SymbolicTransition.nextConfig,
          Programmable.beqTakenTransition, Programmable.beqTakenLabel,
          Programmable.beqTakenUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.memExpr = mem
        exact eval_memExpr pc regs mem

/-- BEQ not-taken handler endpoint matches the authoritative symbolic update. -/
theorem beqHandler_not_taken_endpoint
    (s : State)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = false) :
    ofConfig (Programmable.beqNotTakenTransition.nextConfig (toConfig s)) = beqHandler s := by
  cases s with
  | mk status pc regs mem =>
      apply state_ext
      · simp [ofConfig, beqHandler_not_taken, hRs1, hRs2, hTaken,
          toConfig, Programmable.configAt, SymbolicTransition.nextConfig,
          Programmable.beqNotTakenTransition]
      · simp only [ofConfig, beqHandler_not_taken, hRs1, hRs2, hTaken,
          toConfig, Programmable.configAt, SymbolicTransition.nextConfig,
          Programmable.beqNotTakenTransition, Programmable.beqNotTakenLabel,
          Programmable.beqFallthroughUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.fallthroughPcExpr =
          Programmable.fallthroughPc pc
        exact eval_fallthroughPcExpr pc regs mem
      · simp only [ofConfig, beqHandler_not_taken, hRs1, hRs2, hTaken,
          toConfig, Programmable.configAt, SymbolicTransition.nextConfig,
          Programmable.beqNotTakenTransition, Programmable.beqNotTakenLabel,
          Programmable.beqFallthroughUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.regsExpr = regs
        exact eval_regsExpr pc regs mem
      · simp only [ofConfig, beqHandler_not_taken, hRs1, hRs2, hTaken,
          toConfig, Programmable.configAt, SymbolicTransition.nextConfig,
          Programmable.beqNotTakenTransition, Programmable.beqNotTakenLabel,
          Programmable.beqFallthroughUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.memExpr = mem
        exact eval_memExpr pc regs mem

/-- GOTO aligned handler endpoint matches the authoritative symbolic update. -/
theorem gotoHandler_aligned_endpoint
    (s : State)
    (hTarget : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) = true) :
    ofConfig (Programmable.gotoAlignedTransition.nextConfig (toConfig s)) = gotoHandler s := by
  cases s with
  | mk status pc regs mem =>
      apply state_ext
      · simp [ofConfig, gotoHandler_aligned, hTarget, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.gotoAlignedTransition]
      · simp only [ofConfig, gotoHandler_aligned, hTarget, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.gotoAlignedTransition,
          Programmable.gotoAlignedLabel, Programmable.gotoUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.gotoTargetExpr =
          Programmable.gotoTarget mem pc
        exact eval_gotoTargetExpr pc regs mem
      · simp only [ofConfig, gotoHandler_aligned, hTarget, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.gotoAlignedTransition,
          Programmable.gotoAlignedLabel, Programmable.gotoUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.regsExpr = regs
        exact eval_regsExpr pc regs mem
      · simp only [ofConfig, gotoHandler_aligned, hTarget, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.gotoAlignedTransition,
          Programmable.gotoAlignedLabel, Programmable.gotoUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.memExpr = mem
        exact eval_memExpr pc regs mem

/-- GOTO misaligned-target handler endpoint matches the authoritative stuck edge. -/
theorem gotoHandler_misalignedTarget_endpoint
    (s : State)
    (hStatus : s.status = .running)
    (hTarget : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) = false) :
    ofConfig (Programmable.gotoMisalignedTargetTransition.nextConfig (toConfig s)) =
      gotoHandler s := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      rw [gotoHandler_misalignedTarget]
      · simp [ofConfig, stuckState, withStatus, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.gotoMisalignedTargetTransition,
          Programmable.gotoMisalignedTargetLabel, Programmable.labelWithGuard,
          Programmable.identityUpdate, StateUpdate.eval]
        constructor
        · rfl
        · constructor <;> rfl
      · exact hTarget



/-- The misaligned-pc edge is present in the running bucket. -/
theorem misalignedPcTransition_mem_running :
    Programmable.misalignedPcTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- The invalid-opcode edge is present in the running bucket. -/
theorem invalidOpcodeTransition_mem_running :
    Programmable.invalidOpcodeTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- The HALT edge is present in the running bucket. -/
theorem haltTransition_mem_running :
    Programmable.haltTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- The ADDI malformed-register edge is present in the running bucket. -/
theorem addiInvalidRegisterTransition_mem_running :
    Programmable.addiInvalidRegisterTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- The ADDI valid edge is present in the running bucket. -/
theorem addiTransition_mem_running :
    Programmable.addiTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- The ADD malformed-register edge is present in the running bucket. -/
theorem addInvalidRegisterTransition_mem_running :
    Programmable.addInvalidRegisterTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- The ADD valid edge is present in the running bucket. -/
theorem addTransition_mem_running :
    Programmable.addTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- The LB malformed-register edge is present in the running bucket. -/
theorem lbInvalidRegisterTransition_mem_running :
    Programmable.lbInvalidRegisterTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- The LB valid edge is present in the running bucket. -/
theorem lbTransition_mem_running :
    Programmable.lbTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- The SB malformed-register edge is present in the running bucket. -/
theorem sbInvalidRegisterTransition_mem_running :
    Programmable.sbInvalidRegisterTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- The SB valid edge is present in the running bucket. -/
theorem sbTransition_mem_running :
    Programmable.sbTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- The BEQ malformed-register edge is present in the running bucket. -/
theorem beqInvalidRegisterTransition_mem_running :
    Programmable.beqInvalidRegisterTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- The BEQ taken/misaligned-target edge is present in the running bucket. -/
theorem beqMisalignedTargetTransition_mem_running :
    Programmable.beqMisalignedTargetTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- The BEQ taken/aligned edge is present in the running bucket. -/
theorem beqTakenTransition_mem_running :
    Programmable.beqTakenTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- The BEQ not-taken edge is present in the running bucket. -/
theorem beqNotTakenTransition_mem_running :
    Programmable.beqNotTakenTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- SRLI valid handler endpoint matches the authoritative symbolic update. -/
theorem srliHandler_valid_endpoint
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    ofConfig (Programmable.srliTransition.nextConfig (toConfig s)) = srliHandler s := by
  cases s with
  | mk status pc regs mem =>
      apply state_ext
      · simp [ofConfig, srliHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.srliTransition]
      · simp only [ofConfig, srliHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.srliTransition, Programmable.srliLabel,
          Programmable.srliUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.fallthroughPcExpr =
          Programmable.fallthroughPc pc
        exact eval_fallthroughPcExpr pc regs mem
      · simp only [ofConfig, srliHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.srliTransition, Programmable.srliLabel,
          Programmable.srliUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.srliRegsExpr =
          Programmable.srliRegs regs mem pc
        exact eval_srliRegsExpr pc regs mem
      · simp only [ofConfig, srliHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.srliTransition, Programmable.srliLabel,
          Programmable.srliUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.memExpr = mem
        exact eval_memExpr pc regs mem

/-- SRAI valid handler endpoint matches the authoritative symbolic update. -/
theorem sraiHandler_valid_endpoint
    (s : State)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    ofConfig (Programmable.sraiTransition.nextConfig (toConfig s)) = sraiHandler s := by
  cases s with
  | mk status pc regs mem =>
      apply state_ext
      · simp [ofConfig, sraiHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.sraiTransition]
      · simp only [ofConfig, sraiHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.sraiTransition, Programmable.sraiLabel,
          Programmable.sraiUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.fallthroughPcExpr =
          Programmable.fallthroughPc pc
        exact eval_fallthroughPcExpr pc regs mem
      · simp only [ofConfig, sraiHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.sraiTransition, Programmable.sraiLabel,
          Programmable.sraiUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.sraiRegsExpr =
          Programmable.sraiRegs regs mem pc
        exact eval_sraiRegsExpr pc regs mem
      · simp only [ofConfig, sraiHandler_valid, hRd, hRs1, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.sraiTransition, Programmable.sraiLabel,
          Programmable.sraiUpdate, StateUpdate.eval]
        change Eval.eval (Programmable.env pc regs mem) Programmable.memExpr = mem
        exact eval_memExpr pc regs mem

/-- The GOTO misaligned-target edge is present in the running bucket. -/
theorem gotoMisalignedTargetTransition_mem_running :
    Programmable.gotoMisalignedTargetTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- The GOTO aligned edge is present in the running bucket. -/
theorem gotoAlignedTransition_mem_running :
    Programmable.gotoAlignedTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]


theorem slliInvalidRegisterTransition_mem_running :
    Programmable.slliInvalidRegisterTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

theorem slliTransition_mem_running :
    Programmable.slliTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

theorem srliInvalidRegisterTransition_mem_running :
    Programmable.srliInvalidRegisterTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

theorem srliTransition_mem_running :
    Programmable.srliTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

theorem sraiInvalidRegisterTransition_mem_running :
    Programmable.sraiInvalidRegisterTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

theorem sraiTransition_mem_running :
    Programmable.sraiTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]


theorem mulInvalidRegisterTransition_mem_running :
    Programmable.mulInvalidRegisterTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

theorem mulTransition_mem_running :
    Programmable.mulTransition ∈ Programmable.C.transAt .running := by
  simp [Programmable.C, Programmable.runningTransitions, Programmable.runningTransitionsPreMul,
    Programmable.runningTransitionsPreSrai, Programmable.runningTransitionsPreSrli]

/-- ADDI malformed-register handler endpoint matches the authoritative stuck edge. -/
theorem addiHandler_invalidRegister_endpoint
    (s : State)
    (hStatus : s.status = .running)
    (h : addiRegistersValid s = false) :
    ofConfig (Programmable.addiInvalidRegisterTransition.nextConfig (toConfig s)) =
      addiHandler s := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      rw [addiHandler_invalidRegister]
      · simp [ofConfig, stuckState, withStatus, toConfig, Programmable.configAt, SymbolicTransition.nextConfig,
          Programmable.addiInvalidRegisterTransition, Programmable.addiInvalidRegisterLabel,
          Programmable.labelWithGuard, Programmable.identityUpdate, StateUpdate.eval]
        constructor
        · rfl
        · constructor <;> rfl
      · exact h

/-- ADD malformed-register handler endpoint matches the authoritative stuck edge. -/
theorem addHandler_invalidRegister_endpoint
    (s : State)
    (hStatus : s.status = .running)
    (h : addRegistersValid s = false) :
    ofConfig (Programmable.addInvalidRegisterTransition.nextConfig (toConfig s)) =
      addHandler s := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      rw [addHandler_invalidRegister]
      · simp [ofConfig, stuckState, withStatus, toConfig, Programmable.configAt, SymbolicTransition.nextConfig,
          Programmable.addInvalidRegisterTransition, Programmable.addInvalidRegisterLabel,
          Programmable.labelWithGuard, Programmable.identityUpdate, StateUpdate.eval]
        constructor
        · rfl
        · constructor <;> rfl
      · exact h

/-- MUL malformed-register handler endpoint matches the authoritative stuck edge. -/
theorem mulHandler_invalidRegister_endpoint
    (s : State)
    (hStatus : s.status = .running)
    (h : mulRegistersValid s = false) :
    ofConfig (Programmable.mulInvalidRegisterTransition.nextConfig (toConfig s)) =
      mulHandler s := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      rw [mulHandler_invalidRegister]
      · simp [ofConfig, stuckState, withStatus, toConfig, Programmable.configAt, SymbolicTransition.nextConfig,
          Programmable.mulInvalidRegisterTransition, Programmable.mulInvalidRegisterLabel,
          Programmable.labelWithGuard, Programmable.identityUpdate, StateUpdate.eval]
        constructor
        · rfl
        · constructor <;> rfl
      · exact h

/-- LB malformed-register handler endpoint matches the authoritative stuck edge. -/
theorem lbHandler_invalidRegister_endpoint
    (s : State)
    (hStatus : s.status = .running)
    (h : lbRegistersValid s = false) :
    ofConfig (Programmable.lbInvalidRegisterTransition.nextConfig (toConfig s)) =
      lbHandler s := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      rw [lbHandler_invalidRegister]
      · simp [ofConfig, stuckState, withStatus, toConfig, Programmable.configAt, SymbolicTransition.nextConfig,
          Programmable.lbInvalidRegisterTransition, Programmable.lbInvalidRegisterLabel,
          Programmable.labelWithGuard, Programmable.identityUpdate, StateUpdate.eval]
        constructor
        · rfl
        · constructor <;> rfl
      · exact h

/-- SB malformed-register handler endpoint matches the authoritative stuck edge. -/
theorem sbHandler_invalidRegister_endpoint
    (s : State)
    (hStatus : s.status = .running)
    (h : sbRegistersValid s = false) :
    ofConfig (Programmable.sbInvalidRegisterTransition.nextConfig (toConfig s)) =
      sbHandler s := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      rw [sbHandler_invalidRegister]
      · simp [ofConfig, stuckState, withStatus, toConfig, Programmable.configAt, SymbolicTransition.nextConfig,
          Programmable.sbInvalidRegisterTransition, Programmable.sbInvalidRegisterLabel,
          Programmable.labelWithGuard, Programmable.identityUpdate, StateUpdate.eval]
        constructor
        · rfl
        · constructor <;> rfl
      · exact h

/-- BEQ malformed-register handler endpoint matches the authoritative stuck edge. -/
theorem beqHandler_invalidRegister_endpoint
    (s : State)
    (hStatus : s.status = .running)
    (h : beqRegistersValid s = false) :
    ofConfig (Programmable.beqInvalidRegisterTransition.nextConfig (toConfig s)) =
      beqHandler s := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      rw [beqHandler_invalidRegister]
      · simp [ofConfig, stuckState, withStatus, toConfig, Programmable.configAt, SymbolicTransition.nextConfig,
          Programmable.beqInvalidRegisterTransition, Programmable.beqInvalidRegisterLabel,
          Programmable.labelWithGuard, Programmable.identityUpdate, StateUpdate.eval]
        constructor
        · rfl
        · constructor <;> rfl
      · exact h

/-- SLLI malformed-register handler endpoint matches the authoritative stuck edge. -/
theorem slliHandler_invalidRegister_endpoint
    (s : State)
    (hStatus : s.status = .running)
    (h : slliRegistersValid s = false) :
    ofConfig (Programmable.slliInvalidRegisterTransition.nextConfig (toConfig s)) =
      slliHandler s := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      rw [slliHandler_invalidRegister]
      · simp [ofConfig, stuckState, withStatus, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.slliInvalidRegisterTransition,
          Programmable.slliInvalidRegisterLabel, Programmable.labelWithGuard,
          Programmable.identityUpdate, StateUpdate.eval]
        constructor
        · rfl
        · constructor <;> rfl
      · exact h

/-- BEQ taken/misaligned-target handler endpoint matches the authoritative stuck edge. -/
theorem beqHandler_taken_misalignedTarget_endpoint
    (s : State)
    (hStatus : s.status = .running)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hTaken : Programmable.beqTaken s.regs s.mem s.pc = true)
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = false) :
    ofConfig (Programmable.beqMisalignedTargetTransition.nextConfig (toConfig s)) =
      beqHandler s := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      rw [beqHandler_taken_misalignedTarget]
      · simp [ofConfig, stuckState, withStatus, toConfig, Programmable.configAt, SymbolicTransition.nextConfig,
          Programmable.beqMisalignedTargetTransition, Programmable.beqMisalignedTargetLabel,
          Programmable.labelWithGuard, Programmable.identityUpdate, StateUpdate.eval]
        constructor
        · rfl
        · constructor <;> rfl
      · exact hRs1
      · exact hRs2
      · exact hTaken
      · exact hTarget



/-! ## Denotes and dispatch-priority helpers for the 1.10 bridge -/

/-- Convert a concrete endpoint equality into the corresponding config endpoint equality. -/
theorem endpoint_nextConfig_toConfig
    {tr : SymbolicTransition Programmable.Status Programmable.Γ}
    {s out : State}
    (h : ofConfig (tr.nextConfig (toConfig s)) = out) :
    tr.nextConfig (toConfig s) = toConfig out := by
  have h' := congrArg toConfig h
  simpa using h'

/-- Malformed ADDI register fields expose at least one invalid register byte. -/
theorem addiRegistersValid_false_cases (s : State)
    (h : addiRegistersValid s = false) :
    Programmable.validRegisterByte (fieldA s) = false ∨
      Programmable.validRegisterByte (fieldB s) = false := by
  unfold addiRegistersValid at h
  by_cases hA : Programmable.validRegisterByte (fieldA s) = true
  · right
    simpa [hA] using h
  · left
    cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all

/-- Malformed ADD register fields expose at least one invalid register byte. -/
theorem addRegistersValid_false_cases (s : State)
    (h : addRegistersValid s = false) :
    Programmable.validRegisterByte (fieldA s) = false ∨
      Programmable.validRegisterByte (fieldB s) = false ∨
      Programmable.validRegisterByte (fieldC s) = false := by
  unfold addRegistersValid at h
  by_cases hA : Programmable.validRegisterByte (fieldA s) = true
  · by_cases hB : Programmable.validRegisterByte (fieldB s) = true
    · simp [hA, hB] at h
      right; right; exact h
    · right; left
      cases hv : Programmable.validRegisterByte (fieldB s) <;> simp_all
  · left
    cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all

/-- Malformed MUL register fields expose at least one invalid register byte. -/
theorem mulRegistersValid_false_cases (s : State)
    (h : mulRegistersValid s = false) :
    Programmable.validRegisterByte (fieldA s) = false ∨
      Programmable.validRegisterByte (fieldB s) = false ∨
      Programmable.validRegisterByte (fieldC s) = false := by
  unfold mulRegistersValid at h
  by_cases hA : Programmable.validRegisterByte (fieldA s) = true
  · by_cases hB : Programmable.validRegisterByte (fieldB s) = true
    · simp [hA, hB] at h
      right; right; exact h
    · right; left
      cases hv : Programmable.validRegisterByte (fieldB s) <;> simp_all
  · left
    cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all

/-- Malformed LB register fields expose at least one invalid register byte. -/
theorem lbRegistersValid_false_cases (s : State)
    (h : lbRegistersValid s = false) :
    Programmable.validRegisterByte (fieldA s) = false ∨
      Programmable.validRegisterByte (fieldB s) = false := by
  unfold lbRegistersValid at h
  by_cases hA : Programmable.validRegisterByte (fieldA s) = true
  · right
    simpa [hA] using h
  · left
    cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all

/-- Malformed SB register fields expose at least one invalid register byte. -/
theorem sbRegistersValid_false_cases (s : State)
    (h : sbRegistersValid s = false) :
    Programmable.validRegisterByte (fieldA s) = false ∨
      Programmable.validRegisterByte (fieldB s) = false := by
  unfold sbRegistersValid at h
  by_cases hA : Programmable.validRegisterByte (fieldA s) = true
  · right
    simpa [hA] using h
  · left
    cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all

/-- Malformed BEQ register fields expose at least one invalid register byte. -/
theorem beqRegistersValid_false_cases (s : State)
    (h : beqRegistersValid s = false) :
    Programmable.validRegisterByte (fieldA s) = false ∨
      Programmable.validRegisterByte (fieldB s) = false := by
  unfold beqRegistersValid at h
  by_cases hA : Programmable.validRegisterByte (fieldA s) = true
  · right
    simpa [hA] using h
  · left
    cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all

/-- SRLI malformed-register handler endpoint matches the authoritative stuck edge. -/
theorem srliHandler_invalidRegister_endpoint
    (s : State)
    (hStatus : s.status = .running)
    (h : srliRegistersValid s = false) :
    ofConfig (Programmable.srliInvalidRegisterTransition.nextConfig (toConfig s)) =
      srliHandler s := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      rw [srliHandler_invalidRegister]
      · simp [ofConfig, stuckState, withStatus, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.srliInvalidRegisterTransition,
          Programmable.srliInvalidRegisterLabel, Programmable.labelWithGuard,
          Programmable.identityUpdate, StateUpdate.eval]
        constructor
        · rfl
        · constructor <;> rfl
      · exact h

/-- Malformed SRLI register fields expose at least one invalid register byte. -/
theorem srliRegistersValid_false_cases (s : State)
    (h : srliRegistersValid s = false) :
    Programmable.validRegisterByte (fieldA s) = false ∨
      Programmable.validRegisterByte (fieldB s) = false := by
  unfold srliRegistersValid at h
  by_cases hA : Programmable.validRegisterByte (fieldA s) = true
  · right
    simp [hA] at h
    exact h
  · left
    cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all

/-- Malformed SLLI register fields expose at least one invalid register byte. -/
theorem slliRegistersValid_false_cases (s : State)
    (h : slliRegistersValid s = false) :
    Programmable.validRegisterByte (fieldA s) = false ∨
      Programmable.validRegisterByte (fieldB s) = false := by
  unfold slliRegistersValid at h
  by_cases hA : Programmable.validRegisterByte (fieldA s) = true
  · right
    simpa [hA] using h
  · left
    cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all

/-- Misaligned-pc pre-dispatch agrees with the authoritative STS edge. -/
theorem misaligned_pc_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = false) :
    Programmable.misalignedPcTransition.denotes (toConfig s)
      (toConfig (stuckState s .misalignedPc)) := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      constructor
      · rfl
      · constructor
        · have hAlign' := hAlign
          simp [Programmable.pcAligned] at hAlign'
          dsimp [Programmable.misalignedPcTransition, Programmable.misalignedPcLabel,
            Programmable.labelWithGuard, Programmable.misalignedPcGuard]
          simp [Eval.eval, Programmable.pcAlignedExpr, toConfig]
          exact hAlign'
        · simpa [stuckState, withStatus, toConfig] using
            Programmable.misaligned_pc_stuck pc regs mem

/-- Invalid-opcode pre-dispatch agrees with the authoritative STS edge. -/
theorem invalid_opcode_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hValid : Programmable.validOpcodeByte (opByte s) = false) :
    Programmable.invalidOpcodeTransition.denotes (toConfig s)
      (toConfig (stuckState s .invalidOpcode)) := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      constructor
      · rfl
      · constructor
        · have hAlign' := hAlign
          simp [Programmable.pcAligned] at hAlign'
          dsimp [Programmable.invalidOpcodeTransition, Programmable.invalidOpcodeLabel,
            Programmable.labelWithGuard, Programmable.invalidOpcodeGuard]
          simp [Eval.eval, Programmable.pcAlignedExpr, Programmable.validOpcodeExpr,
            Programmable.opByteExpr, Programmable.byteAtPcExpr, Programmable.pcFieldAddrExpr,
            toConfig]
          refine ⟨hAlign', ?_⟩
          change Programmable.validOpcodeByte (Programmable.opByte mem pc) = false
          simpa [opByte, Programmable.opByte] using hValid
        · simpa [stuckState, withStatus, toConfig] using
            Programmable.invalid_opcode_stuck pc regs mem

/-- HALT pre-dispatch agrees with the authoritative STS edge. -/
theorem halt_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.haltOpcode) :
    Programmable.haltTransition.denotes (toConfig s)
      (toConfig (haltedState s)) := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      simpa [haltedState, withStatus, toConfig] using
        Programmable.halt_step_denotes pc regs mem hAlign hOp

/-- Valid ADDI denotes the concrete ADDI handler endpoint. -/
theorem addi_valid_denotes_to_handler
    (s : State)
    (hEntry : HandlerEntryCondition .addi s)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.addiTransition.denotes (toConfig s) (toConfig (addiHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (addiHandler_valid_endpoint s hRd hRs1)
  rw [← hcfg]
  exact addi_authority_denotes_of_entry s hEntry hRd hRs1

/-- Valid ADD denotes the concrete ADD handler endpoint. -/
theorem add_valid_denotes_to_handler
    (s : State)
    (hEntry : HandlerEntryCondition .add s)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    Programmable.addTransition.denotes (toConfig s) (toConfig (addHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (addHandler_valid_endpoint s hRd hRs1 hRs2)
  rw [← hcfg]
  exact add_authority_denotes_of_entry s hEntry hRd hRs1 hRs2

/-- Valid MUL denotes the concrete MUL handler endpoint. -/
theorem mul_valid_denotes_to_handler
    (s : State)
    (hEntry : HandlerEntryCondition .mul s)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    Programmable.mulTransition.denotes (toConfig s) (toConfig (mulHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (mulHandler_valid_endpoint s hRd hRs1 hRs2)
  rw [← hcfg]
  exact mul_authority_denotes_of_entry s hEntry hRd hRs1 hRs2

/-- Valid SLLI denotes the concrete SLLI handler endpoint. -/
theorem slli_valid_denotes_to_handler
    (s : State)
    (hEntry : HandlerEntryCondition .slli s)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.slliTransition.denotes (toConfig s) (toConfig (slliHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (slliHandler_valid_endpoint s hRd hRs1)
  rw [← hcfg]
  exact slli_authority_denotes_of_entry s hEntry hRd hRs1

/-- Valid LB denotes the concrete LB handler endpoint. -/
theorem lb_valid_denotes_to_handler
    (s : State)
    (hEntry : HandlerEntryCondition .lb s)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.lbTransition.denotes (toConfig s) (toConfig (lbHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (lbHandler_valid_endpoint s hRd hRs1)
  rw [← hcfg]
  exact lb_authority_denotes_of_entry s hEntry hRd hRs1

/-- Valid SB denotes the concrete SB handler endpoint. -/
theorem sb_valid_denotes_to_handler
    (s : State)
    (hEntry : HandlerEntryCondition .sb s)
    (hRs2 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.sbTransition.denotes (toConfig s) (toConfig (sbHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (sbHandler_valid_endpoint s hRs2 hRs1)
  rw [← hcfg]
  exact sb_authority_denotes_of_entry s hEntry hRs2 hRs1

/-- Valid BEQ taken/aligned denotes the concrete BEQ handler endpoint. -/
theorem beq_taken_aligned_denotes_to_handler
    (s : State)
    (hEntry : HandlerEntryCondition .beq s)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hEq : Programmable.readReg s.regs (Programmable.beqRs1 s.mem s.pc) =
      Programmable.readReg s.regs (Programmable.beqRs2 s.mem s.pc))
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = true) :
    Programmable.beqTakenTransition.denotes (toConfig s) (toConfig (beqHandler s)) := by
  have hTaken : Programmable.beqTaken s.regs s.mem s.pc = true := by
    simp [Programmable.beqTaken, hEq]
  have hcfg := endpoint_nextConfig_toConfig
    (beqHandler_taken_aligned_endpoint s hRs1 hRs2 hTaken hTarget)
  rw [← hcfg]
  exact beq_taken_authority_denotes_of_entry s hEntry hRs1 hRs2 hEq hTarget

/-- Valid BEQ not-taken denotes the concrete BEQ handler endpoint. -/
theorem beq_not_taken_denotes_to_handler
    (s : State)
    (hEntry : HandlerEntryCondition .beq s)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hNe : Programmable.readReg s.regs (Programmable.beqRs1 s.mem s.pc) ≠
      Programmable.readReg s.regs (Programmable.beqRs2 s.mem s.pc)) :
    Programmable.beqNotTakenTransition.denotes (toConfig s) (toConfig (beqHandler s)) := by
  have hTaken : Programmable.beqTaken s.regs s.mem s.pc = false := by
    simp [Programmable.beqTaken, hNe]
  have hcfg := endpoint_nextConfig_toConfig
    (beqHandler_not_taken_endpoint s hRs1 hRs2 hTaken)
  rw [← hcfg]
  exact beq_not_taken_authority_denotes_of_entry s hEntry hRs1 hRs2 hNe


/-- The concrete malformed-register condition enables the authoritative ADDI invalid-register guard. -/
theorem addi_invalidRegister_guard_eval
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.addiOpcode)
    (hInvalid : addiRegistersValid s = false) :
    Eval.evalBool (toConfig s).env Programmable.addiInvalidRegisterGuard = true := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      dsimp [Programmable.addiInvalidRegisterGuard]
      simp [Eval.eval, Programmable.pcAlignedExpr, Programmable.opcodeEqExpr,
        Programmable.opByteExpr, Programmable.byteAtPcExpr, Programmable.pcFieldAddrExpr,
        Programmable.validRegisterExpr, Programmable.fieldAExpr, Programmable.fieldBExpr,
        Programmable.memExpr, Programmable.pcExpr, Programmable.env, Eval.memLoad,
        Eval.BvBinOp.apply, toConfig, Programmable.configAt]
      have hAlign' := hAlign
      simp [Programmable.pcAligned] at hAlign'
      refine ⟨hAlign', ?_, ?_⟩
      · change mem pc = Programmable.addiOpcode
        simpa [opByte, Programmable.opByte, Programmable.pcFieldAddr] using hOp
      · have hcases := addiRegistersValid_false_cases
            ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)
            hInvalid
        rcases hcases with hbad | hbad
        · left
          change (mem (pc + 1#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldA, Programmable.fieldA, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad
        · right
          change (mem (pc + 2#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldB, Programmable.fieldB, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad

/-- Valid SRLI denotes the concrete SRLI handler endpoint. -/
theorem srli_valid_denotes_to_handler
    (s : State)
    (hEntry : HandlerEntryCondition .srli s)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.srliTransition.denotes (toConfig s) (toConfig (srliHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (srliHandler_valid_endpoint s hRd hRs1)
  rw [← hcfg]
  exact srli_authority_denotes_of_entry s hEntry hRd hRs1

/-- The concrete malformed-register condition enables the authoritative SLLI invalid-register guard. -/
theorem slli_invalidRegister_guard_eval
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.slliOpcode)
    (hInvalid : slliRegistersValid s = false) :
    Eval.evalBool (toConfig s).env Programmable.slliInvalidRegisterGuard = true := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      dsimp [Programmable.slliInvalidRegisterGuard]
      simp [Eval.eval, Programmable.pcAlignedExpr, Programmable.opcodeEqExpr,
        Programmable.opByteExpr, Programmable.byteAtPcExpr, Programmable.pcFieldAddrExpr,
        Programmable.validRegisterExpr, Programmable.fieldAExpr, Programmable.fieldBExpr,
        Programmable.memExpr, Programmable.pcExpr, Programmable.env, Eval.memLoad,
        Eval.BvBinOp.apply, toConfig, Programmable.configAt]
      have hAlign' := hAlign
      simp [Programmable.pcAligned] at hAlign'
      refine ⟨hAlign', ?_, ?_⟩
      · change mem pc = Programmable.slliOpcode
        simpa [opByte, Programmable.opByte, Programmable.pcFieldAddr] using hOp
      · have hcases := slliRegistersValid_false_cases
            ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)
            hInvalid
        rcases hcases with hbad | hbad
        · left
          change (mem (pc + 1#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldA, Programmable.fieldA, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad
        · right
          change (mem (pc + 2#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldB, Programmable.fieldB, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad

/-- The concrete malformed-register condition enables the authoritative SRLI invalid-register guard. -/
theorem srli_invalidRegister_guard_eval
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.srliOpcode)
    (hInvalid : srliRegistersValid s = false) :
    Eval.evalBool (toConfig s).env Programmable.srliInvalidRegisterGuard = true := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      dsimp [Programmable.srliInvalidRegisterGuard]
      simp [Eval.eval, Programmable.pcAlignedExpr, Programmable.opcodeEqExpr,
        Programmable.opByteExpr, Programmable.byteAtPcExpr, Programmable.pcFieldAddrExpr,
        Programmable.validRegisterExpr, Programmable.fieldAExpr, Programmable.fieldBExpr,
        Programmable.memExpr, Programmable.pcExpr, Programmable.env, Eval.memLoad,
        Eval.BvBinOp.apply, toConfig, Programmable.configAt]
      have hAlign' := hAlign
      simp [Programmable.pcAligned] at hAlign'
      refine ⟨hAlign', ?_, ?_⟩
      · change mem pc = Programmable.srliOpcode
        simpa [opByte, Programmable.opByte, Programmable.pcFieldAddr] using hOp
      · have hcases := srliRegistersValid_false_cases
            ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)
            hInvalid
        rcases hcases with hbad | hbad
        · left
          change (mem (pc + 1#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldA, Programmable.fieldA, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad
        · right
          change (mem (pc + 2#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldB, Programmable.fieldB, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad

/-- The authoritative SRLI invalid-register edge denotes its own endpoint. -/
theorem srli_invalidRegister_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.srliOpcode)
    (hInvalid : srliRegistersValid s = false) :
    Programmable.srliInvalidRegisterTransition.denotes (toConfig s)
      (Programmable.srliInvalidRegisterTransition.nextConfig (toConfig s)) := by
  constructor
  · cases s with
    | mk status pc regs mem =>
        simp at hStatus
        subst status
        rfl
  · constructor
    · exact srli_invalidRegister_guard_eval s hStatus hAlign hOp hInvalid
    · rfl

/-- The authoritative SRLI invalid-register edge denotes the concrete handler endpoint. -/
theorem srli_invalidRegister_denotes_to_handler
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.srliOpcode)
    (hInvalid : srliRegistersValid s = false) :
    Programmable.srliInvalidRegisterTransition.denotes (toConfig s) (toConfig (srliHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (srliHandler_invalidRegister_endpoint s hStatus hInvalid)
  rw [← hcfg]
  exact srli_invalidRegister_authority_denotes s hStatus hAlign hOp hInvalid

/-- SRAI malformed-register handler endpoint matches the authoritative stuck edge. -/
theorem sraiHandler_invalidRegister_endpoint
    (s : State)
    (hStatus : s.status = .running)
    (h : sraiRegistersValid s = false) :
    ofConfig (Programmable.sraiInvalidRegisterTransition.nextConfig (toConfig s)) =
      sraiHandler s := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      rw [sraiHandler_invalidRegister]
      · simp [ofConfig, stuckState, withStatus, toConfig, Programmable.configAt,
          SymbolicTransition.nextConfig, Programmable.sraiInvalidRegisterTransition,
          Programmable.sraiInvalidRegisterLabel, Programmable.labelWithGuard,
          Programmable.identityUpdate, StateUpdate.eval]
        constructor
        · rfl
        · constructor <;> rfl
      · exact h

/-- Malformed SRAI register fields expose at least one invalid register byte. -/
theorem sraiRegistersValid_false_cases (s : State)
    (h : sraiRegistersValid s = false) :
    Programmable.validRegisterByte (fieldA s) = false ∨
      Programmable.validRegisterByte (fieldB s) = false := by
  unfold sraiRegistersValid at h
  by_cases hA : Programmable.validRegisterByte (fieldA s) = true
  · right
    simp [hA] at h
    exact h
  · left
    cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all

/-- Valid SRAI denotes the concrete SRAI handler endpoint. -/
theorem srai_valid_denotes_to_handler
    (s : State)
    (hEntry : HandlerEntryCondition .srai s)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    Programmable.sraiTransition.denotes (toConfig s) (toConfig (sraiHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (sraiHandler_valid_endpoint s hRd hRs1)
  rw [← hcfg]
  exact srai_authority_denotes_of_entry s hEntry hRd hRs1

/-- The concrete malformed-register condition enables the authoritative SRAI invalid-register guard. -/
theorem srai_invalidRegister_guard_eval
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.sraiOpcode)
    (hInvalid : sraiRegistersValid s = false) :
    Eval.evalBool (toConfig s).env Programmable.sraiInvalidRegisterGuard = true := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      dsimp [Programmable.sraiInvalidRegisterGuard]
      simp [Eval.eval, Programmable.pcAlignedExpr, Programmable.opcodeEqExpr,
        Programmable.opByteExpr, Programmable.byteAtPcExpr, Programmable.pcFieldAddrExpr,
        Programmable.validRegisterExpr, Programmable.fieldAExpr, Programmable.fieldBExpr,
        Programmable.memExpr, Programmable.pcExpr, Programmable.env, Eval.memLoad,
        Eval.BvBinOp.apply, toConfig, Programmable.configAt]
      have hAlign' := hAlign
      simp [Programmable.pcAligned] at hAlign'
      refine ⟨hAlign', ?_, ?_⟩
      · change mem pc = Programmable.sraiOpcode
        simpa [opByte, Programmable.opByte, Programmable.pcFieldAddr] using hOp
      · have hcases := sraiRegistersValid_false_cases
            ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)
            hInvalid
        rcases hcases with hbad | hbad
        · left
          change (mem (pc + 1#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldA, Programmable.fieldA, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad
        · right
          change (mem (pc + 2#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldB, Programmable.fieldB, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad

/-- The authoritative SRAI invalid-register edge denotes its own endpoint. -/
theorem srai_invalidRegister_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.sraiOpcode)
    (hInvalid : sraiRegistersValid s = false) :
    Programmable.sraiInvalidRegisterTransition.denotes (toConfig s)
      (Programmable.sraiInvalidRegisterTransition.nextConfig (toConfig s)) := by
  constructor
  · cases s with
    | mk status pc regs mem =>
        simp at hStatus
        subst status
        rfl
  · constructor
    · exact srai_invalidRegister_guard_eval s hStatus hAlign hOp hInvalid
    · rfl

/-- The authoritative SRAI invalid-register edge denotes the concrete handler endpoint. -/
theorem srai_invalidRegister_denotes_to_handler
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.sraiOpcode)
    (hInvalid : sraiRegistersValid s = false) :
    Programmable.sraiInvalidRegisterTransition.denotes (toConfig s) (toConfig (sraiHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (sraiHandler_invalidRegister_endpoint s hStatus hInvalid)
  rw [← hcfg]
  exact srai_invalidRegister_authority_denotes s hStatus hAlign hOp hInvalid

/-- The authoritative SLLI invalid-register edge denotes its own endpoint. -/
theorem slli_invalidRegister_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.slliOpcode)
    (hInvalid : slliRegistersValid s = false) :
    Programmable.slliInvalidRegisterTransition.denotes (toConfig s)
      (Programmable.slliInvalidRegisterTransition.nextConfig (toConfig s)) := by
  constructor
  · cases s with
    | mk status pc regs mem =>
        simp at hStatus
        subst status
        rfl
  · constructor
    · exact slli_invalidRegister_guard_eval s hStatus hAlign hOp hInvalid
    · rfl

/-- The authoritative SLLI invalid-register edge denotes the concrete handler endpoint. -/
theorem slli_invalidRegister_denotes_to_handler
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.slliOpcode)
    (hInvalid : slliRegistersValid s = false) :
    Programmable.slliInvalidRegisterTransition.denotes (toConfig s) (toConfig (slliHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (slliHandler_invalidRegister_endpoint s hStatus hInvalid)
  rw [← hcfg]
  exact slli_invalidRegister_authority_denotes s hStatus hAlign hOp hInvalid

/-- The authoritative ADDI invalid-register edge denotes its own endpoint. -/
theorem addi_invalidRegister_denotes_next
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.addiOpcode)
    (hInvalid : addiRegistersValid s = false) :
    Programmable.addiInvalidRegisterTransition.denotes (toConfig s) (Programmable.addiInvalidRegisterTransition.nextConfig (toConfig s)) := by
  constructor
  · cases s with
    | mk status pc regs mem =>
        simp at hStatus
        subst status
        rfl
  · constructor
    · exact addi_invalidRegister_guard_eval s hStatus hAlign hOp hInvalid
    · rfl

/-- The authoritative ADDI invalid-register edge denotes the concrete handler endpoint. -/
theorem addi_invalidRegister_denotes_to_handler
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.addiOpcode)
    (hInvalid : addiRegistersValid s = false) :
    Programmable.addiInvalidRegisterTransition.denotes (toConfig s) (toConfig (addiHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (addiHandler_invalidRegister_endpoint s hStatus hInvalid)
  rw [← hcfg]
  exact addi_invalidRegister_denotes_next s hStatus hAlign hOp hInvalid

/-- The concrete malformed-register condition enables the authoritative MUL invalid-register guard. -/
theorem mul_invalidRegister_guard_eval
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.mulOpcode)
    (hInvalid : mulRegistersValid s = false) :
    Eval.evalBool (toConfig s).env Programmable.mulInvalidRegisterGuard = true := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      dsimp [Programmable.mulInvalidRegisterGuard]
      simp [Eval.eval, Programmable.pcAlignedExpr, Programmable.opcodeEqExpr,
        Programmable.opByteExpr, Programmable.byteAtPcExpr, Programmable.pcFieldAddrExpr,
        Programmable.validRegisterExpr, Programmable.fieldAExpr, Programmable.fieldBExpr,
        Programmable.fieldCExpr, Programmable.memExpr, Programmable.pcExpr, Programmable.env,
        Eval.memLoad, Eval.BvBinOp.apply, toConfig, Programmable.configAt]
      have hAlign' := hAlign
      simp [Programmable.pcAligned] at hAlign'
      refine ⟨hAlign', ?_, ?_⟩
      · change mem pc = Programmable.mulOpcode
        simpa [opByte, Programmable.opByte, Programmable.pcFieldAddr] using hOp
      · have hcases := mulRegistersValid_false_cases
            ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)
            hInvalid
        rcases hcases with hbad | hbad | hbad
        · left; left
          change (mem (pc + 1#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldA, Programmable.fieldA, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad
        · left; right
          change (mem (pc + 2#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldB, Programmable.fieldB, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad
        · right
          change (mem (pc + 3#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldC, Programmable.fieldC, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad

/-- The authoritative MUL invalid-register edge denotes its own endpoint. -/
theorem mul_invalidRegister_authority_denotes
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.mulOpcode)
    (hInvalid : mulRegistersValid s = false) :
    Programmable.mulInvalidRegisterTransition.denotes (toConfig s)
      (Programmable.mulInvalidRegisterTransition.nextConfig (toConfig s)) := by
  constructor
  · cases s with
    | mk status pc regs mem =>
        simp at hStatus
        subst status
        rfl
  · constructor
    · exact mul_invalidRegister_guard_eval s hStatus hAlign hOp hInvalid
    · rfl

/-- The authoritative MUL invalid-register edge denotes the concrete handler endpoint. -/
theorem mul_invalidRegister_denotes_to_handler
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.mulOpcode)
    (hInvalid : mulRegistersValid s = false) :
    Programmable.mulInvalidRegisterTransition.denotes (toConfig s) (toConfig (mulHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (mulHandler_invalidRegister_endpoint s hStatus hInvalid)
  rw [← hcfg]
  exact mul_invalidRegister_authority_denotes s hStatus hAlign hOp hInvalid

/-- The concrete malformed-register condition enables the authoritative ADD invalid-register guard. -/
theorem add_invalidRegister_guard_eval
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.addOpcode)
    (hInvalid : addRegistersValid s = false) :
    Eval.evalBool (toConfig s).env Programmable.addInvalidRegisterGuard = true := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      dsimp [Programmable.addInvalidRegisterGuard]
      simp [Eval.eval, Programmable.pcAlignedExpr, Programmable.opcodeEqExpr,
        Programmable.opByteExpr, Programmable.byteAtPcExpr, Programmable.pcFieldAddrExpr,
        Programmable.validRegisterExpr, Programmable.fieldAExpr, Programmable.fieldBExpr,
        Programmable.fieldCExpr, Programmable.memExpr, Programmable.pcExpr, Programmable.env,
        Eval.memLoad, Eval.BvBinOp.apply, toConfig, Programmable.configAt]
      have hAlign' := hAlign
      simp [Programmable.pcAligned] at hAlign'
      refine ⟨hAlign', ?_, ?_⟩
      · change mem pc = Programmable.addOpcode
        simpa [opByte, Programmable.opByte, Programmable.pcFieldAddr] using hOp
      · have hcases := addRegistersValid_false_cases
            ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)
            hInvalid
        rcases hcases with hbad | hbad | hbad
        · left; left
          change (mem (pc + 1#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldA, Programmable.fieldA, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad
        · left; right
          change (mem (pc + 2#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldB, Programmable.fieldB, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad
        · right
          change (mem (pc + 3#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldC, Programmable.fieldC, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad

/-- The authoritative ADD invalid-register edge denotes its own endpoint. -/
theorem add_invalidRegister_denotes_next
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.addOpcode)
    (hInvalid : addRegistersValid s = false) :
    Programmable.addInvalidRegisterTransition.denotes (toConfig s)
      (Programmable.addInvalidRegisterTransition.nextConfig (toConfig s)) := by
  constructor
  · cases s with
    | mk status pc regs mem =>
        simp at hStatus
        subst status
        rfl
  · constructor
    · exact add_invalidRegister_guard_eval s hStatus hAlign hOp hInvalid
    · rfl

/-- The authoritative ADD invalid-register edge denotes the concrete handler endpoint. -/
theorem add_invalidRegister_denotes_to_handler
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.addOpcode)
    (hInvalid : addRegistersValid s = false) :
    Programmable.addInvalidRegisterTransition.denotes (toConfig s) (toConfig (addHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (addHandler_invalidRegister_endpoint s hStatus hInvalid)
  rw [← hcfg]
  exact add_invalidRegister_denotes_next s hStatus hAlign hOp hInvalid

/-- The concrete malformed-register condition enables the authoritative LB invalid-register guard. -/
theorem lb_invalidRegister_guard_eval
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.lbOpcode)
    (hInvalid : lbRegistersValid s = false) :
    Eval.evalBool (toConfig s).env Programmable.lbInvalidRegisterGuard = true := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      dsimp [Programmable.lbInvalidRegisterGuard]
      simp [Eval.eval, Programmable.pcAlignedExpr, Programmable.opcodeEqExpr,
        Programmable.opByteExpr, Programmable.byteAtPcExpr, Programmable.pcFieldAddrExpr,
        Programmable.validRegisterExpr, Programmable.fieldAExpr, Programmable.fieldBExpr,
        Programmable.memExpr, Programmable.pcExpr, Programmable.env, Eval.memLoad,
        Eval.BvBinOp.apply, toConfig, Programmable.configAt]
      have hAlign' := hAlign
      simp [Programmable.pcAligned] at hAlign'
      refine ⟨hAlign', ?_, ?_⟩
      · change mem pc = Programmable.lbOpcode
        simpa [opByte, Programmable.opByte, Programmable.pcFieldAddr] using hOp
      · have hcases := lbRegistersValid_false_cases
            ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)
            hInvalid
        rcases hcases with hbad | hbad
        · left
          change (mem (pc + 1#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldA, Programmable.fieldA, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad
        · right
          change (mem (pc + 2#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldB, Programmable.fieldB, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad

/-- The authoritative LB invalid-register edge denotes its own endpoint. -/
theorem lb_invalidRegister_denotes_next
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.lbOpcode)
    (hInvalid : lbRegistersValid s = false) :
    Programmable.lbInvalidRegisterTransition.denotes (toConfig s) (Programmable.lbInvalidRegisterTransition.nextConfig (toConfig s)) := by
  constructor
  · cases s with
    | mk status pc regs mem =>
        simp at hStatus
        subst status
        rfl
  · constructor
    · exact lb_invalidRegister_guard_eval s hStatus hAlign hOp hInvalid
    · rfl

/-- The authoritative LB invalid-register edge denotes the concrete handler endpoint. -/
theorem lb_invalidRegister_denotes_to_handler
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.lbOpcode)
    (hInvalid : lbRegistersValid s = false) :
    Programmable.lbInvalidRegisterTransition.denotes (toConfig s) (toConfig (lbHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (lbHandler_invalidRegister_endpoint s hStatus hInvalid)
  rw [← hcfg]
  exact lb_invalidRegister_denotes_next s hStatus hAlign hOp hInvalid

/-- The concrete malformed-register condition enables the authoritative SB invalid-register guard. -/
theorem sb_invalidRegister_guard_eval
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.sbOpcode)
    (hInvalid : sbRegistersValid s = false) :
    Eval.evalBool (toConfig s).env Programmable.sbInvalidRegisterGuard = true := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      dsimp [Programmable.sbInvalidRegisterGuard]
      simp [Eval.eval, Programmable.pcAlignedExpr, Programmable.opcodeEqExpr,
        Programmable.opByteExpr, Programmable.byteAtPcExpr, Programmable.pcFieldAddrExpr,
        Programmable.validRegisterExpr, Programmable.fieldAExpr, Programmable.fieldBExpr,
        Programmable.memExpr, Programmable.pcExpr, Programmable.env, Eval.memLoad,
        Eval.BvBinOp.apply, toConfig, Programmable.configAt]
      have hAlign' := hAlign
      simp [Programmable.pcAligned] at hAlign'
      refine ⟨hAlign', ?_, ?_⟩
      · change mem pc = Programmable.sbOpcode
        simpa [opByte, Programmable.opByte, Programmable.pcFieldAddr] using hOp
      · have hcases := sbRegistersValid_false_cases
            ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)
            hInvalid
        rcases hcases with hbad | hbad
        · left
          change (mem (pc + 1#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldA, Programmable.fieldA, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad
        · right
          change (mem (pc + 2#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldB, Programmable.fieldB, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad

/-- The authoritative SB invalid-register edge denotes its own endpoint. -/
theorem sb_invalidRegister_denotes_next
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.sbOpcode)
    (hInvalid : sbRegistersValid s = false) :
    Programmable.sbInvalidRegisterTransition.denotes (toConfig s) (Programmable.sbInvalidRegisterTransition.nextConfig (toConfig s)) := by
  constructor
  · cases s with
    | mk status pc regs mem =>
        simp at hStatus
        subst status
        rfl
  · constructor
    · exact sb_invalidRegister_guard_eval s hStatus hAlign hOp hInvalid
    · rfl

/-- The authoritative SB invalid-register edge denotes the concrete handler endpoint. -/
theorem sb_invalidRegister_denotes_to_handler
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.sbOpcode)
    (hInvalid : sbRegistersValid s = false) :
    Programmable.sbInvalidRegisterTransition.denotes (toConfig s) (toConfig (sbHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (sbHandler_invalidRegister_endpoint s hStatus hInvalid)
  rw [← hcfg]
  exact sb_invalidRegister_denotes_next s hStatus hAlign hOp hInvalid

/-- The concrete malformed-register condition enables the authoritative BEQ invalid-register guard. -/
theorem beq_invalidRegister_guard_eval
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.beqOpcode)
    (hInvalid : beqRegistersValid s = false) :
    Eval.evalBool (toConfig s).env Programmable.beqInvalidRegisterGuard = true := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      dsimp [Programmable.beqInvalidRegisterGuard]
      simp [Eval.eval, Programmable.pcAlignedExpr, Programmable.opcodeEqExpr,
        Programmable.opByteExpr, Programmable.byteAtPcExpr, Programmable.pcFieldAddrExpr,
        Programmable.validRegisterExpr, Programmable.fieldAExpr, Programmable.fieldBExpr,
        Programmable.memExpr, Programmable.pcExpr, Programmable.env, Eval.memLoad,
        Eval.BvBinOp.apply, toConfig, Programmable.configAt]
      have hAlign' := hAlign
      simp [Programmable.pcAligned] at hAlign'
      refine ⟨hAlign', ?_, ?_⟩
      · change mem pc = Programmable.beqOpcode
        simpa [opByte, Programmable.opByte, Programmable.pcFieldAddr] using hOp
      · have hcases := beqRegistersValid_false_cases
            ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)
            hInvalid
        rcases hcases with hbad | hbad
        · left
          change (mem (pc + 1#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldA, Programmable.fieldA, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad
        · right
          change (mem (pc + 2#Programmable.addrWidth)).ult (BitVec.ofNat Programmable.byteWidth Programmable.numRegs) = false
          simpa [fieldB, Programmable.fieldB, Programmable.pcFieldAddr, Programmable.validRegisterByte] using hbad

/-- The authoritative BEQ invalid-register edge denotes its own endpoint. -/
theorem beq_invalidRegister_denotes_next
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.beqOpcode)
    (hInvalid : beqRegistersValid s = false) :
    Programmable.beqInvalidRegisterTransition.denotes (toConfig s) (Programmable.beqInvalidRegisterTransition.nextConfig (toConfig s)) := by
  constructor
  · cases s with
    | mk status pc regs mem =>
        simp at hStatus
        subst status
        rfl
  · constructor
    · exact beq_invalidRegister_guard_eval s hStatus hAlign hOp hInvalid
    · rfl

/-- The authoritative BEQ invalid-register edge denotes the concrete handler endpoint. -/
theorem beq_invalidRegister_denotes_to_handler
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.beqOpcode)
    (hInvalid : beqRegistersValid s = false) :
    Programmable.beqInvalidRegisterTransition.denotes (toConfig s) (toConfig (beqHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (beqHandler_invalidRegister_endpoint s hStatus hInvalid)
  rw [← hcfg]
  exact beq_invalidRegister_denotes_next s hStatus hAlign hOp hInvalid

/-- Taken BEQ with a misaligned target denotes the concrete BEQ stuck endpoint. -/
theorem beq_taken_misalignedTarget_denotes_to_handler
    (s : State)
    (hStatus : s.status = .running)
    (hEntry : HandlerEntryCondition .beq s)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hEq : Programmable.readReg s.regs (Programmable.beqRs1 s.mem s.pc) =
      Programmable.readReg s.regs (Programmable.beqRs2 s.mem s.pc))
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = false) :
    Programmable.beqMisalignedTargetTransition.denotes (toConfig s) (toConfig (beqHandler s)) := by
  have hTaken : Programmable.beqTaken s.regs s.mem s.pc = true := by
    simp [Programmable.beqTaken, hEq]
  have hcfg := endpoint_nextConfig_toConfig
    (beqHandler_taken_misalignedTarget_endpoint s hStatus hRs1 hRs2 hTaken hTarget)
  rw [← hcfg]
  exact beq_misaligned_target_authority_denotes_of_entry s hEntry hRs1 hRs2 hEq hTarget

/-- Aligned-target GOTO denotes the concrete GOTO handler endpoint. -/
theorem goto_aligned_denotes_to_handler
    (s : State)
    (hEntry : HandlerEntryCondition .goto s)
    (hTarget : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) = true) :
    Programmable.gotoAlignedTransition.denotes (toConfig s) (toConfig (gotoHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (gotoHandler_aligned_endpoint s hTarget)
  rw [← hcfg]
  exact goto_aligned_authority_denotes_of_entry s hEntry hTarget

/-- Misaligned-target GOTO denotes the concrete GOTO stuck endpoint. -/
theorem goto_misalignedTarget_denotes_to_handler
    (s : State)
    (hStatus : s.status = .running)
    (hEntry : HandlerEntryCondition .goto s)
    (hTarget : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) = false) :
    Programmable.gotoMisalignedTargetTransition.denotes (toConfig s) (toConfig (gotoHandler s)) := by
  have hcfg := endpoint_nextConfig_toConfig (gotoHandler_misalignedTarget_endpoint s hStatus hTarget)
  rw [← hcfg]
  exact goto_misaligned_target_authority_denotes_of_entry s hEntry hTarget

/-- Running states are never classified as terminal by pre-dispatch. -/
theorem dispatchCase_running_ne_terminal
    (s : State)
    (hStatus : s.status = .running) :
    dispatchCase s ≠ .terminal := by
  intro h
  have hterm := (dispatchCase_terminal_iff s).1 h
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      simp [terminal, terminalStatus] at hterm

/-- Halted states are classified as terminal by pre-dispatch. -/
theorem dispatchCase_halted_terminal (pc : Programmable.Addr)
    (regs : Programmable.Regs) (mem : Programmable.Mem) :
    dispatchCase { status := Programmable.Status.halted, pc := pc, regs := regs, mem := mem } =
      .terminal := by
  rfl

/-- Stuck states are classified as terminal by pre-dispatch. -/
theorem dispatchCase_stuck_terminal (reason : Programmable.StuckReason)
    (pc : Programmable.Addr) (regs : Programmable.Regs) (mem : Programmable.Mem) :
    dispatchCase { status := Programmable.Status.stuck reason, pc := pc, regs := regs, mem := mem } =
      .terminal := by
  rfl

/-- Misaligned pc has priority before opcode fetch/decode. -/
theorem dispatchCase_misalignedPc_of_running
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = false) :
    dispatchCase s = .misalignedPc := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      simp [dispatchCase, hAlign]

/-- Invalid opcode is selected after aligned fetch and before HALT/handler dispatch. -/
theorem dispatchCase_invalidOpcode_of_running
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hValid : Programmable.validOpcodeByte (opByte s) = false) :
    dispatchCase s = .invalidOpcode := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      simp [dispatchCase, hAlign, hValid]

/-- HALT is selected after alignment and valid-opcode checks. -/
theorem dispatchCase_halt_of_running
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.haltOpcode) :
    dispatchCase s = .halt := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      simp [dispatchCase, hAlign, hOp, Programmable.validOpcodeByte, Programmable.opcodeLimit, Programmable.haltOpcode]

/-- ADDI opcode dispatches to the ADDI handler after pre-dispatch checks. -/
theorem dispatchCase_handler_addi_of_running
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.addiOpcode) :
    dispatchCase s = .handler .addi := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      simp [dispatchCase, hAlign, hOp, handlerKindOfOpcode?, Programmable.validOpcodeByte, Programmable.opcodeLimit,
        Programmable.haltOpcode, Programmable.addiOpcode]

/-- ADD opcode dispatches to the ADD handler after pre-dispatch checks. -/
theorem dispatchCase_handler_add_of_running
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.addOpcode) :
    dispatchCase s = .handler .add := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      simp [dispatchCase, hAlign, hOp, handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.addOpcode]

/-- LB opcode dispatches to the LB handler after pre-dispatch checks. -/
theorem dispatchCase_handler_lb_of_running
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.lbOpcode) :
    dispatchCase s = .handler .lb := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      simp [dispatchCase, hAlign, hOp, handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.lbOpcode]

/-- SB opcode dispatches to the SB handler after pre-dispatch checks. -/
theorem dispatchCase_handler_sb_of_running
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.sbOpcode) :
    dispatchCase s = .handler .sb := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      simp [dispatchCase, hAlign, hOp, handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.sbOpcode]

/-- BEQ opcode dispatches to the BEQ handler after pre-dispatch checks. -/
theorem dispatchCase_handler_beq_of_running
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.beqOpcode) :
    dispatchCase s = .handler .beq := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      simp [dispatchCase, hAlign, hOp, handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.beqOpcode]

/-- GOTO opcode dispatches to the GOTO handler after pre-dispatch checks. -/
theorem dispatchCase_handler_goto_of_running
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.gotoOpcode) :
    dispatchCase s = .handler .goto := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      simp [dispatchCase, hAlign, hOp, handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.gotoOpcode]

/-- SLLI opcode dispatches to the SLLI handler after pre-dispatch checks. -/
theorem dispatchCase_handler_slli_of_running
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.slliOpcode) :
    dispatchCase s = .handler .slli := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      simp [dispatchCase, hAlign, hOp, handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.slliOpcode]

/-- SRLI opcode dispatches to the SRLI handler after pre-dispatch checks. -/
theorem dispatchCase_handler_srli_of_running
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.srliOpcode) :
    dispatchCase s = .handler .srli := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      simp [dispatchCase, hAlign, hOp, handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.srliOpcode]

/-- SRAI opcode dispatches to the SRAI handler after pre-dispatch checks. -/
theorem dispatchCase_handler_srai_of_running
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.sraiOpcode) :
    dispatchCase s = .handler .srai := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      simp [dispatchCase, hAlign, hOp, handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.sraiOpcode]


/-- MUL opcode dispatches to the MUL handler after pre-dispatch checks. -/
theorem dispatchCase_handler_mul_of_running
    (s : State)
    (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.mulOpcode) :
    dispatchCase s = .handler .mul := by
  cases s with
  | mk status pc regs mem =>
      simp at hStatus
      subst status
      simp [dispatchCase, hAlign, hOp, handlerKindOfOpcode?, Programmable.validOpcodeByte,
        Programmable.opcodeLimit, Programmable.haltOpcode, Programmable.mulOpcode]

/-- Valid ADDI register fields preserve ADDI handler dispatch. -/
theorem dispatchCase_addi_valid_facts
    (s : State) (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.addiOpcode)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    dispatchCase s = .handler .addi ∧ addiRegistersValid s = true := by
  exact ⟨dispatchCase_handler_addi_of_running s hStatus hAlign hOp,
    by simp [addiRegistersValid, hRd, hRs1]⟩

/-- Malformed ADDI register fields preserve ADDI handler dispatch. -/
theorem dispatchCase_addi_invalidRegister_facts
    (s : State) (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.addiOpcode)
    (hInvalid : addiRegistersValid s = false) :
    dispatchCase s = .handler .addi ∧ addiRegistersValid s = false := by
  exact ⟨dispatchCase_handler_addi_of_running s hStatus hAlign hOp, hInvalid⟩

/-- Valid ADD register fields preserve ADD handler dispatch. -/
theorem dispatchCase_add_valid_facts
    (s : State) (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.addOpcode)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldC s) = true) :
    dispatchCase s = .handler .add ∧ addRegistersValid s = true := by
  exact ⟨dispatchCase_handler_add_of_running s hStatus hAlign hOp,
    by simp [addRegistersValid, hRd, hRs1, hRs2]⟩

/-- Malformed ADD register fields preserve ADD handler dispatch. -/
theorem dispatchCase_add_invalidRegister_facts
    (s : State) (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.addOpcode)
    (hInvalid : addRegistersValid s = false) :
    dispatchCase s = .handler .add ∧ addRegistersValid s = false := by
  exact ⟨dispatchCase_handler_add_of_running s hStatus hAlign hOp, hInvalid⟩

/-- Valid LB register fields preserve LB handler dispatch. -/
theorem dispatchCase_lb_valid_facts
    (s : State) (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.lbOpcode)
    (hRd : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    dispatchCase s = .handler .lb ∧ lbRegistersValid s = true := by
  exact ⟨dispatchCase_handler_lb_of_running s hStatus hAlign hOp,
    by simp [lbRegistersValid, hRd, hRs1]⟩

/-- Malformed LB register fields preserve LB handler dispatch. -/
theorem dispatchCase_lb_invalidRegister_facts
    (s : State) (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.lbOpcode)
    (hInvalid : lbRegistersValid s = false) :
    dispatchCase s = .handler .lb ∧ lbRegistersValid s = false := by
  exact ⟨dispatchCase_handler_lb_of_running s hStatus hAlign hOp, hInvalid⟩

/-- Valid SB register fields preserve SB handler dispatch. -/
theorem dispatchCase_sb_valid_facts
    (s : State) (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.sbOpcode)
    (hRs2 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs1 : Programmable.validRegisterByte (fieldB s) = true) :
    dispatchCase s = .handler .sb ∧ sbRegistersValid s = true := by
  exact ⟨dispatchCase_handler_sb_of_running s hStatus hAlign hOp,
    by simp [sbRegistersValid, hRs2, hRs1]⟩

/-- Malformed SB register fields preserve SB handler dispatch. -/
theorem dispatchCase_sb_invalidRegister_facts
    (s : State) (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.sbOpcode)
    (hInvalid : sbRegistersValid s = false) :
    dispatchCase s = .handler .sb ∧ sbRegistersValid s = false := by
  exact ⟨dispatchCase_handler_sb_of_running s hStatus hAlign hOp, hInvalid⟩

/-- Valid BEQ register fields preserve BEQ handler dispatch. -/
theorem dispatchCase_beq_valid_facts
    (s : State) (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.beqOpcode)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true) :
    dispatchCase s = .handler .beq ∧ beqRegistersValid s = true := by
  exact ⟨dispatchCase_handler_beq_of_running s hStatus hAlign hOp,
    by simp [beqRegistersValid, hRs1, hRs2]⟩

/-- Malformed BEQ register fields preserve BEQ handler dispatch. -/
theorem dispatchCase_beq_invalidRegister_facts
    (s : State) (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.beqOpcode)
    (hInvalid : beqRegistersValid s = false) :
    dispatchCase s = .handler .beq ∧ beqRegistersValid s = false := by
  exact ⟨dispatchCase_handler_beq_of_running s hStatus hAlign hOp, hInvalid⟩

/-- BEQ taken/aligned branch facts after opcode dispatch. -/
theorem dispatchCase_beq_taken_aligned_facts
    (s : State) (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.beqOpcode)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hEq : Programmable.readReg s.regs (Programmable.beqRs1 s.mem s.pc) =
      Programmable.readReg s.regs (Programmable.beqRs2 s.mem s.pc))
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = true) :
    dispatchCase s = .handler .beq ∧ beqRegistersValid s = true ∧
      Programmable.beqTaken s.regs s.mem s.pc = true ∧
      Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = true := by
  exact ⟨dispatchCase_handler_beq_of_running s hStatus hAlign hOp,
    by simp [beqRegistersValid, hRs1, hRs2],
    by simp [Programmable.beqTaken, hEq], hTarget⟩

/-- BEQ taken/misaligned-target branch facts after opcode dispatch. -/
theorem dispatchCase_beq_taken_misalignedTarget_facts
    (s : State) (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.beqOpcode)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hEq : Programmable.readReg s.regs (Programmable.beqRs1 s.mem s.pc) =
      Programmable.readReg s.regs (Programmable.beqRs2 s.mem s.pc))
    (hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = false) :
    dispatchCase s = .handler .beq ∧ beqRegistersValid s = true ∧
      Programmable.beqTaken s.regs s.mem s.pc = true ∧
      Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = false := by
  exact ⟨dispatchCase_handler_beq_of_running s hStatus hAlign hOp,
    by simp [beqRegistersValid, hRs1, hRs2],
    by simp [Programmable.beqTaken, hEq], hTarget⟩

/-- BEQ not-taken branch facts after opcode dispatch. -/
theorem dispatchCase_beq_not_taken_facts
    (s : State) (hStatus : s.status = .running)
    (hAlign : Programmable.pcAligned s.pc = true)
    (hOp : opByte s = Programmable.beqOpcode)
    (hRs1 : Programmable.validRegisterByte (fieldA s) = true)
    (hRs2 : Programmable.validRegisterByte (fieldB s) = true)
    (hNe : Programmable.readReg s.regs (Programmable.beqRs1 s.mem s.pc) ≠
      Programmable.readReg s.regs (Programmable.beqRs2 s.mem s.pc)) :
    dispatchCase s = .handler .beq ∧ beqRegistersValid s = true ∧
      Programmable.beqTaken s.regs s.mem s.pc = false := by
  exact ⟨dispatchCase_handler_beq_of_running s hStatus hAlign hOp,
    by simp [beqRegistersValid, hRs1, hRs2],
    by simp [Programmable.beqTaken, hNe]⟩



/-! ## Concrete.step soundness for the 1.10 bridge -/

/-- Every executable concrete step is realized by one authoritative `Programmable.C` edge. -/
theorem step_sound_to_C
    {s t : State}
    (h : step s = some t) :
    ∃ tr, Programmable.C.toLTS.Tr (toConfig s) tr (toConfig t) := by
  have handlerComplete : ∀ op : Programmable.Byte,
      Programmable.validOpcodeByte op = true → op ≠ Programmable.haltOpcode →
        ∃ kind, handlerKindOfOpcode? op = some kind := handlerKindOfOpcode_complete
  generalize hcase : dispatchCase s = c
  cases c with
  | terminal =>
      have hnone : step s = none := by
        simpa [step] using (stepWithHandlers_none_iff_dispatch_terminal handlers s).2 hcase
      rw [hnone] at h
      cases h
  | misalignedPc =>
      have hfacts : s.status = .running ∧ Programmable.pcAligned s.pc = false := by
        cases s with
        | mk status pc regs mem =>
            cases status <;> simp [dispatchCase] at hcase ⊢
            cases hAlign : Programmable.pcAligned pc <;> simp_all
            by_cases hValid : Programmable.validOpcodeByte
                (opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)) = true
            · simp [hValid] at hcase
              by_cases hHalt : opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State) = Programmable.haltOpcode
              · simp [hHalt] at hcase
              · rcases handlerComplete _ hValid hHalt with ⟨kind, hk⟩
                simp [hHalt, hk] at hcase
            · simp [hValid] at hcase
      rcases hfacts with ⟨hStatus, hAlign⟩
      have hstep := step_misaligned s hcase
      have ht : t = stuckState s .misalignedPc := by
        rw [hstep] at h
        exact (Option.some.inj h).symm
      subst t
      exact ⟨Programmable.misalignedPcTransition,
        ⟨by simpa [toConfig, Programmable.configAt, hStatus] using misalignedPcTransition_mem_running, misaligned_pc_authority_denotes s hStatus hAlign⟩⟩
  | invalidOpcode =>
      have hfacts : s.status = .running ∧ Programmable.pcAligned s.pc = true ∧
          Programmable.validOpcodeByte (opByte s) = false := by
        cases s with
        | mk status pc regs mem =>
            cases status with
            | running =>
                unfold dispatchCase at hcase
                by_cases hAlign : Programmable.pcAligned pc = true
                · simp [hAlign] at hcase
                  by_cases hValid : Programmable.validOpcodeByte
                      (opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)) = true
                  · simp [hValid] at hcase
                    by_cases hHalt : opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State) = Programmable.haltOpcode
                    · simp [hHalt] at hcase
                    · rcases handlerComplete _ hValid hHalt with ⟨kind, hk⟩
                      simp [hHalt, hk] at hcase
                  · have hValidFalse : Programmable.validOpcodeByte
                        (opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)) = false := by
                      cases hv : Programmable.validOpcodeByte
                          (opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)) <;> simp_all
                    exact ⟨rfl, hAlign, hValidFalse⟩
                · simp [hAlign] at hcase
            | halted => simp [dispatchCase] at hcase
            | stuck reason => simp [dispatchCase] at hcase
      rcases hfacts with ⟨hStatus, hAlign, hValid⟩
      have hstep := step_invalidOpcode s hcase
      have ht : t = stuckState s .invalidOpcode := by
        rw [hstep] at h
        exact (Option.some.inj h).symm
      subst t
      exact ⟨Programmable.invalidOpcodeTransition,
        ⟨by simpa [toConfig, Programmable.configAt, hStatus] using invalidOpcodeTransition_mem_running,
          invalid_opcode_authority_denotes s hStatus hAlign hValid⟩⟩
  | halt =>
      have hfacts : s.status = .running ∧ Programmable.pcAligned s.pc = true ∧
          opByte s = Programmable.haltOpcode := by
        cases s with
        | mk status pc regs mem =>
            cases status with
            | running =>
                unfold dispatchCase at hcase
                by_cases hAlign : Programmable.pcAligned pc = true
                · simp [hAlign] at hcase
                  by_cases hValid : Programmable.validOpcodeByte
                      (opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State)) = true
                  · simp [hValid] at hcase
                    by_cases hHalt : opByte ({ status := Programmable.Status.running, pc := pc, regs := regs, mem := mem } : State) = Programmable.haltOpcode
                    · simp [hHalt] at hcase
                      exact ⟨rfl, hAlign, hHalt⟩
                    · rcases handlerComplete _ hValid hHalt with ⟨kind, hk⟩
                      simp [hHalt, hk] at hcase
                  · simp [hValid] at hcase
                · simp [hAlign] at hcase
            | halted => simp [dispatchCase] at hcase
            | stuck reason => simp [dispatchCase] at hcase
      rcases hfacts with ⟨hStatus, hAlign, hOp⟩
      have hstep := step_halt s hcase
      have ht : t = haltedState s := by
        rw [hstep] at h
        exact (Option.some.inj h).symm
      subst t
      exact ⟨Programmable.haltTransition,
        ⟨by simpa [toConfig, Programmable.configAt, hStatus] using haltTransition_mem_running, halt_authority_denotes s hStatus hAlign hOp⟩⟩
  | handler kind =>
      cases kind with
      | addi =>
          have hEntry := dispatchCase_handler_entry hcase
          have hstep := step_addi s hcase
          have ht : t = addiHandler s := by
            rw [hstep] at h
            exact (Option.some.inj h).symm
          subst t
          by_cases hRegs : addiRegistersValid s = true
          · have hfields : Programmable.validRegisterByte (fieldA s) = true ∧
                Programmable.validRegisterByte (fieldB s) = true := by
              unfold addiRegistersValid at hRegs
              by_cases hA : Programmable.validRegisterByte (fieldA s) = true
              · simp [hA] at hRegs
                exact ⟨hA, hRegs⟩
              · cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all
            rcases hfields with ⟨hRd, hRs1⟩
            exact ⟨Programmable.addiTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hEntry.1] using addiTransition_mem_running, addi_valid_denotes_to_handler s hEntry hRd hRs1⟩⟩
          · have hInvalid : addiRegistersValid s = false := by
              cases hv : addiRegistersValid s <;> simp_all
            rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
            have hOp := handlerKindOfOpcode_addi hKind
            exact ⟨Programmable.addiInvalidRegisterTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hStatus] using addiInvalidRegisterTransition_mem_running,
                addi_invalidRegister_denotes_to_handler s hStatus hAlign hOp hInvalid⟩⟩
      | add =>
          have hEntry := dispatchCase_handler_entry hcase
          have hstep := step_add s hcase
          have ht : t = addHandler s := by
            rw [hstep] at h
            exact (Option.some.inj h).symm
          subst t
          by_cases hRegs : addRegistersValid s = true
          · have hfields : Programmable.validRegisterByte (fieldA s) = true ∧
                Programmable.validRegisterByte (fieldB s) = true ∧
                Programmable.validRegisterByte (fieldC s) = true := by
              unfold addRegistersValid at hRegs
              by_cases hA : Programmable.validRegisterByte (fieldA s) = true
              · by_cases hB : Programmable.validRegisterByte (fieldB s) = true
                · simp [hA, hB] at hRegs
                  exact ⟨hA, hB, hRegs⟩
                · cases hv : Programmable.validRegisterByte (fieldB s) <;> simp_all
              · cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all
            rcases hfields with ⟨hRd, hRs1, hRs2⟩
            exact ⟨Programmable.addTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hEntry.1] using addTransition_mem_running, add_valid_denotes_to_handler s hEntry hRd hRs1 hRs2⟩⟩
          · have hInvalid : addRegistersValid s = false := by
              cases hv : addRegistersValid s <;> simp_all
            rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
            have hOp := handlerKindOfOpcode_add hKind
            exact ⟨Programmable.addInvalidRegisterTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hStatus] using addInvalidRegisterTransition_mem_running,
                add_invalidRegister_denotes_to_handler s hStatus hAlign hOp hInvalid⟩⟩
      | lb =>
          have hEntry := dispatchCase_handler_entry hcase
          have hstep := step_lb s hcase
          have ht : t = lbHandler s := by
            rw [hstep] at h
            exact (Option.some.inj h).symm
          subst t
          by_cases hRegs : lbRegistersValid s = true
          · have hfields : Programmable.validRegisterByte (fieldA s) = true ∧
                Programmable.validRegisterByte (fieldB s) = true := by
              unfold lbRegistersValid at hRegs
              by_cases hA : Programmable.validRegisterByte (fieldA s) = true
              · simp [hA] at hRegs
                exact ⟨hA, hRegs⟩
              · cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all
            rcases hfields with ⟨hRd, hRs1⟩
            exact ⟨Programmable.lbTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hEntry.1] using lbTransition_mem_running, lb_valid_denotes_to_handler s hEntry hRd hRs1⟩⟩
          · have hInvalid : lbRegistersValid s = false := by
              cases hv : lbRegistersValid s <;> simp_all
            rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
            have hOp := handlerKindOfOpcode_lb hKind
            exact ⟨Programmable.lbInvalidRegisterTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hStatus] using lbInvalidRegisterTransition_mem_running,
                lb_invalidRegister_denotes_to_handler s hStatus hAlign hOp hInvalid⟩⟩
      | sb =>
          have hEntry := dispatchCase_handler_entry hcase
          have hstep := step_sb s hcase
          have ht : t = sbHandler s := by
            rw [hstep] at h
            exact (Option.some.inj h).symm
          subst t
          by_cases hRegs : sbRegistersValid s = true
          · have hfields : Programmable.validRegisterByte (fieldA s) = true ∧
                Programmable.validRegisterByte (fieldB s) = true := by
              unfold sbRegistersValid at hRegs
              by_cases hA : Programmable.validRegisterByte (fieldA s) = true
              · simp [hA] at hRegs
                exact ⟨hA, hRegs⟩
              · cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all
            rcases hfields with ⟨hRs2, hRs1⟩
            exact ⟨Programmable.sbTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hEntry.1] using sbTransition_mem_running, sb_valid_denotes_to_handler s hEntry hRs2 hRs1⟩⟩
          · have hInvalid : sbRegistersValid s = false := by
              cases hv : sbRegistersValid s <;> simp_all
            rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
            have hOp := handlerKindOfOpcode_sb hKind
            exact ⟨Programmable.sbInvalidRegisterTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hStatus] using sbInvalidRegisterTransition_mem_running,
                sb_invalidRegister_denotes_to_handler s hStatus hAlign hOp hInvalid⟩⟩
      | beq =>
          have hEntry := dispatchCase_handler_entry hcase
          have hstep := step_beq s hcase
          have ht : t = beqHandler s := by
            rw [hstep] at h
            exact (Option.some.inj h).symm
          subst t
          by_cases hRegs : beqRegistersValid s = true
          · have hfields : Programmable.validRegisterByte (fieldA s) = true ∧
                Programmable.validRegisterByte (fieldB s) = true := by
              unfold beqRegistersValid at hRegs
              by_cases hA : Programmable.validRegisterByte (fieldA s) = true
              · simp [hA] at hRegs
                exact ⟨hA, hRegs⟩
              · cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all
            rcases hfields with ⟨hRs1, hRs2⟩
            by_cases hEq : Programmable.readReg s.regs (Programmable.beqRs1 s.mem s.pc) =
                Programmable.readReg s.regs (Programmable.beqRs2 s.mem s.pc)
            · by_cases hTarget : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = true
              · exact ⟨Programmable.beqTakenTransition,
                  ⟨by simpa [toConfig, Programmable.configAt, hEntry.1] using beqTakenTransition_mem_running,
                    beq_taken_aligned_denotes_to_handler s hEntry hRs1 hRs2 hEq hTarget⟩⟩
              · have hTargetFalse : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) = false := by
                  cases hv : Programmable.pcAligned (Programmable.beqTarget s.mem s.pc) <;> simp_all
                exact ⟨Programmable.beqMisalignedTargetTransition,
                  ⟨by simpa [toConfig, Programmable.configAt, hEntry.1] using beqMisalignedTargetTransition_mem_running,
                    beq_taken_misalignedTarget_denotes_to_handler s hEntry.1 hEntry hRs1 hRs2 hEq hTargetFalse⟩⟩
            · exact ⟨Programmable.beqNotTakenTransition,
                ⟨by simpa [toConfig, Programmable.configAt, hEntry.1] using beqNotTakenTransition_mem_running,
                  beq_not_taken_denotes_to_handler s hEntry hRs1 hRs2 hEq⟩⟩
          · have hInvalid : beqRegistersValid s = false := by
              cases hv : beqRegistersValid s <;> simp_all
            rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
            have hOp := handlerKindOfOpcode_beq hKind
            exact ⟨Programmable.beqInvalidRegisterTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hStatus] using beqInvalidRegisterTransition_mem_running,
                beq_invalidRegister_denotes_to_handler s hStatus hAlign hOp hInvalid⟩⟩
      | goto =>
          have hEntry := dispatchCase_handler_entry hcase
          have hstep := step_goto s hcase
          have ht : t = gotoHandler s := by
            rw [hstep] at h
            exact (Option.some.inj h).symm
          subst t
          by_cases hTarget : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) = true
          · exact ⟨Programmable.gotoAlignedTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hEntry.1] using gotoAlignedTransition_mem_running,
                goto_aligned_denotes_to_handler s hEntry hTarget⟩⟩
          · have hTargetFalse : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) = false := by
              cases hv : Programmable.pcAligned (Programmable.gotoTarget s.mem s.pc) <;> simp_all
            exact ⟨Programmable.gotoMisalignedTargetTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hEntry.1] using gotoMisalignedTargetTransition_mem_running,
                goto_misalignedTarget_denotes_to_handler s hEntry.1 hEntry hTargetFalse⟩⟩
      | slli =>
          have hEntry := dispatchCase_handler_entry hcase
          have hstep := step_slli s hcase
          have ht : t = slliHandler s := by
            rw [hstep] at h
            exact (Option.some.inj h).symm
          subst t
          by_cases hRegs : slliRegistersValid s = true
          · have hfields : Programmable.validRegisterByte (fieldA s) = true ∧
                Programmable.validRegisterByte (fieldB s) = true := by
              unfold slliRegistersValid at hRegs
              by_cases hA : Programmable.validRegisterByte (fieldA s) = true
              · simp [hA] at hRegs
                exact ⟨hA, hRegs⟩
              · cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all
            rcases hfields with ⟨hRd, hRs1⟩
            exact ⟨Programmable.slliTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hEntry.1] using slliTransition_mem_running,
                slli_valid_denotes_to_handler s hEntry hRd hRs1⟩⟩
          · have hInvalid : slliRegistersValid s = false := by
              cases hv : slliRegistersValid s <;> simp_all
            rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
            have hOp := handlerKindOfOpcode_slli hKind
            exact ⟨Programmable.slliInvalidRegisterTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hStatus] using slliInvalidRegisterTransition_mem_running,
                slli_invalidRegister_denotes_to_handler s hStatus hAlign hOp hInvalid⟩⟩
      | srli =>
          have hEntry := dispatchCase_handler_entry hcase
          have hstep := step_srli s hcase
          have ht : t = srliHandler s := by
            rw [hstep] at h
            exact (Option.some.inj h).symm
          subst t
          by_cases hRegs : srliRegistersValid s = true
          · have hfields : Programmable.validRegisterByte (fieldA s) = true ∧
                Programmable.validRegisterByte (fieldB s) = true := by
              unfold srliRegistersValid at hRegs
              by_cases hA : Programmable.validRegisterByte (fieldA s) = true
              · simp [hA] at hRegs
                exact ⟨hA, hRegs⟩
              · cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all
            rcases hfields with ⟨hRd, hRs1⟩
            exact ⟨Programmable.srliTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hEntry.1] using srliTransition_mem_running,
                srli_valid_denotes_to_handler s hEntry hRd hRs1⟩⟩
          · have hInvalid : srliRegistersValid s = false := by
              cases hv : srliRegistersValid s <;> simp_all
            rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
            have hOp := handlerKindOfOpcode_srli hKind
            exact ⟨Programmable.srliInvalidRegisterTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hStatus] using srliInvalidRegisterTransition_mem_running,
                srli_invalidRegister_denotes_to_handler s hStatus hAlign hOp hInvalid⟩⟩
      | srai =>
          have hEntry := dispatchCase_handler_entry hcase
          have hstep := step_srai s hcase
          have ht : t = sraiHandler s := by
            rw [hstep] at h
            exact (Option.some.inj h).symm
          subst t
          by_cases hRegs : sraiRegistersValid s = true
          · have hfields : Programmable.validRegisterByte (fieldA s) = true ∧
                Programmable.validRegisterByte (fieldB s) = true := by
              unfold sraiRegistersValid at hRegs
              by_cases hA : Programmable.validRegisterByte (fieldA s) = true
              · simp [hA] at hRegs
                exact ⟨hA, hRegs⟩
              · cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all
            rcases hfields with ⟨hRd, hRs1⟩
            exact ⟨Programmable.sraiTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hEntry.1] using sraiTransition_mem_running,
                srai_valid_denotes_to_handler s hEntry hRd hRs1⟩⟩
          · have hInvalid : sraiRegistersValid s = false := by
              cases hv : sraiRegistersValid s <;> simp_all
            rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
            have hOp := handlerKindOfOpcode_srai hKind
            exact ⟨Programmable.sraiInvalidRegisterTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hStatus] using sraiInvalidRegisterTransition_mem_running,
                srai_invalidRegister_denotes_to_handler s hStatus hAlign hOp hInvalid⟩⟩
      | mul =>
          have hEntry := dispatchCase_handler_entry hcase
          have hstep := step_mul s hcase
          have ht : t = mulHandler s := by
            rw [hstep] at h
            exact (Option.some.inj h).symm
          subst t
          by_cases hRegs : mulRegistersValid s = true
          · have hfields : Programmable.validRegisterByte (fieldA s) = true ∧
                Programmable.validRegisterByte (fieldB s) = true ∧
                  Programmable.validRegisterByte (fieldC s) = true := by
              unfold mulRegistersValid at hRegs
              by_cases hA : Programmable.validRegisterByte (fieldA s) = true
              · by_cases hB : Programmable.validRegisterByte (fieldB s) = true
                · simp [hA, hB] at hRegs
                  exact ⟨hA, hB, hRegs⟩
                · cases hv : Programmable.validRegisterByte (fieldB s) <;> simp_all
              · cases hv : Programmable.validRegisterByte (fieldA s) <;> simp_all
            exact ⟨Programmable.mulTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hEntry.1] using mulTransition_mem_running,
                mul_valid_denotes_to_handler s hEntry hfields.1 hfields.2.1 hfields.2.2⟩⟩
          · have hInvalid : mulRegistersValid s = false := by
              cases hv : mulRegistersValid s <;> simp_all
            rcases hEntry with ⟨hStatus, hAlign, _hValidOpcode, _hNotHalt, hKind⟩
            have hOp := handlerKindOfOpcode_mul hKind
            exact ⟨Programmable.mulInvalidRegisterTransition,
              ⟨by simpa [toConfig, Programmable.configAt, hStatus] using mulInvalidRegisterTransition_mem_running,
                mul_invalidRegister_denotes_to_handler s hStatus hAlign hOp hInvalid⟩⟩


/-! ## Programmable.C completeness for the 1.10 bridge -/

/-- Every one-step authoritative `Programmable.C` transition from a concrete image
state lands back in the concrete image and is selected by `step`. -/
theorem step_complete_from_C
    {s : State} {cfg' : Config Programmable.Status Programmable.Γ} {tr}
    (h : Programmable.C.toLTS.Tr (toConfig s) tr cfg') :
    ∃ t : State,
      cfg' = toConfig t ∧ step s = some t := by
  have hStatus : s.status = .running := by
    rcases h with ⟨hmem, _hden⟩
    cases s with
    | mk status pc regs mem =>
        cases status with
        | running => rfl
        | halted =>
            simp [toConfig, Programmable.configAt, Programmable.C] at hmem
        | stuck reason =>
            simp [toConfig, Programmable.configAt, Programmable.C] at hmem
  have hStepSome : ∃ t : State, step s = some t := by
    generalize hcase : dispatchCase s = c
    cases c with
    | terminal =>
        exact False.elim (dispatchCase_running_ne_terminal s hStatus hcase)
    | misalignedPc =>
        exact ⟨stuckState s .misalignedPc, step_misaligned s hcase⟩
    | invalidOpcode =>
        exact ⟨stuckState s .invalidOpcode, step_invalidOpcode s hcase⟩
    | halt =>
        exact ⟨haltedState s, step_halt s hcase⟩
    | handler kind =>
        cases kind with
        | addi => exact ⟨addiHandler s, step_addi s hcase⟩
        | add => exact ⟨addHandler s, step_add s hcase⟩
        | lb => exact ⟨lbHandler s, step_lb s hcase⟩
        | sb => exact ⟨sbHandler s, step_sb s hcase⟩
        | beq => exact ⟨beqHandler s, step_beq s hcase⟩
        | goto => exact ⟨gotoHandler s, step_goto s hcase⟩
        | slli => exact ⟨slliHandler s, step_slli s hcase⟩
        | srli => exact ⟨srliHandler s, step_srli s hcase⟩
        | srai => exact ⟨sraiHandler s, step_srai s hcase⟩
        | mul => exact ⟨mulHandler s, step_mul s hcase⟩
  rcases hStepSome with ⟨t, ht⟩
  rcases step_sound_to_C ht with ⟨tr₀, h₀⟩
  have hcfg : toConfig t = cfg' := Programmable.single_step_deterministic h₀ h
  exact ⟨t, hcfg.symm, ht⟩

/-- Concrete `step` inherits one-step uniqueness from `Programmable.C` determinism. -/
theorem step_unique
    {s t₁ t₂ : State}
    (h₁ : step s = some t₁)
    (h₂ : step s = some t₂) :
    t₁ = t₂ := by
  rcases step_sound_to_C h₁ with ⟨tr₁, hc₁⟩
  rcases step_sound_to_C h₂ with ⟨tr₂, hc₂⟩
  have hcfg : toConfig t₁ = toConfig t₂ := Programmable.single_step_deterministic hc₁ hc₂
  exact toConfig_injective hcfg


/-! ## Final 1.10 bridge wrappers -/

/-- Bundled iff form of the concrete-step / authoritative-STS one-step bridge. -/
theorem step_iff_C_step
    {s t : State} :
    step s = some t ↔
      ∃ tr, Programmable.C.toLTS.Tr (toConfig s) tr (toConfig t) := by
  constructor
  · intro h
    exact step_sound_to_C h
  · intro hC
    rcases hC with ⟨tr, htr⟩
    rcases step_complete_from_C htr with ⟨t', hcfg, hstep⟩
    have ht : t = t' := toConfig_injective hcfg
    subst t'
    exact hstep

/-- Concrete non-step exactly matches absence of authoritative `Programmable.C` steps. -/
theorem terminal_iff_C_no_step
    {s : State} :
    step s = none ↔
      ∀ cfg' tr, ¬ Programmable.C.toLTS.Tr (toConfig s) tr cfg' := by
  constructor
  · intro hnone cfg' tr htr
    rcases step_complete_from_C htr with ⟨t, _hcfg, hstep⟩
    rw [hnone] at hstep
    cases hstep
  · intro hNo
    cases hstep : step s with
    | none => rfl
    | some t =>
        rcases step_sound_to_C hstep with ⟨tr, htr⟩
        exact False.elim (hNo (toConfig t) tr htr)

/-- Concrete state with zero registers and default-zero memory, useful for
examples and native checks. -/
def zeroState (status : Programmable.Status := .running)
    (pc : Programmable.Addr := 0#32) : State :=
  { status := status
    pc := pc
    regs := Programmable.zeroRegs
    mem := Programmable.zeroMem }

/-- Test/helper state at pc zero with supplied registers and memory. -/
def stateAtZero (regs : Programmable.Regs) (mem : Programmable.Mem) : State :=
  { status := .running
    pc := 0#32
    regs := regs
    mem := mem }

example : readReg (zeroState) Programmable.x0 = 0#32 := by
  native_decide

example : readReg (writeReg (zeroState) 1#3 0x2a#32) 1#3 = 0x2a#32 := by
  native_decide

example : writeReg (zeroState) Programmable.x0 0x2a#32 = zeroState := by
  simp

example : (instrBytes (zeroState)).op = 0#8 := by
  native_decide

example : decodePrimitive? (zeroState) = .ok .halt := by
  simp [decodePrimitive?, instrBytes, opByte, fieldA, fieldB, fieldC, zeroState,
    Programmable.opByte, Programmable.fieldA, Programmable.fieldB, Programmable.fieldC,
    Programmable.pcFieldAddr, Programmable.zeroMem, Encoding.decodePrimitive?, Programmable.haltOpcode]


example : dispatchCase (zeroState .halted) = .terminal := by
  native_decide

example : dispatchCase (zeroState (.stuck .invalidOpcode)) = .terminal := by
  native_decide

example : dispatchCase (zeroState .running 1#32) = .misalignedPc := by
  native_decide

example :
    let s := { zeroState with mem := Eval.memStore Programmable.zeroMem 0#32 0xff#8 }
    dispatchCase s = .invalidOpcode := by
  native_decide

example :
    let mem :=
      Eval.memStore
        (Eval.memStore
          (Eval.memStore Programmable.zeroMem 1#32 0xaa#8)
          2#32 0xbb#8)
        3#32 0xcc#8
    let s := { zeroState with mem := mem }
    dispatchCase s = .halt := by
  native_decide

example :
    let mem := Eval.memStore Programmable.zeroMem 0#32 Programmable.addiOpcode
    let s := { zeroState with mem := mem }
    dispatchCase s = .handler .addi := by
  native_decide

example (s : State) (h : dispatchCase s = .misalignedPc) :
    stepWithHandlers identityHandlers s = some (stuckState s .misalignedPc) :=
  stepWithHandlers_misaligned identityHandlers s h

example (s : State) :
    TerminalOf (stepWithHandlers identityHandlers) s ↔ terminal s = true :=
  stepWithHandlers_terminal_iff identityHandlers s


example :
    let s := stateAtZero (Programmable.writeReg Programmable.zeroRegs (2#3) (20#32)) Programmable.lbByteFFMem
    lbRegistersValid s = true := by
  native_decide

example :
    let s := stateAtZero (Programmable.writeReg Programmable.zeroRegs (2#3) (20#32)) Programmable.lbByteFFMem
    (lbHandler s).status = .running := by
  native_decide

example :
    let s := stateAtZero (Programmable.writeReg Programmable.zeroRegs (2#3) (20#32)) Programmable.lbByteFFMem
    (lbHandler s).pc = 4#32 := by
  native_decide

example :
    let s := stateAtZero (Programmable.writeReg Programmable.zeroRegs (2#3) (20#32)) Programmable.lbByteFFMem
    Programmable.readReg (lbHandler s).regs 1#3 = 0x000000ff#32 := by
  native_decide

example :
    let s := stateAtZero (Programmable.writeReg Programmable.zeroRegs (2#3) (20#32)) Programmable.lbNegativeOffsetMem
    Programmable.readReg (lbHandler s).regs 1#3 = 0x33#32 := by
  native_decide

example :
    let s := stateAtZero (Programmable.writeReg Programmable.zeroRegs (2#3) (0xffffffff#32)) Programmable.lbWraparoundAddrMem
    Programmable.readReg (lbHandler s).regs 1#3 = 0x44#32 := by
  native_decide

example :
    let s := stateAtZero (Programmable.writeReg Programmable.zeroRegs (2#3) (20#32)) Programmable.lbX0DestinationMem
    Programmable.readReg (lbHandler s).regs Programmable.x0 = 0#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.lbInvalidRegisterMem
    lbRegistersValid s = false := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.lbInvalidRegisterMem
    (lbHandler s).status = .stuck .invalidRegister := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.lbByteFFMem
    dispatchCase s = .handler .lb := by
  native_decide

example (s : State) (h : dispatchCase s = .handler .lb) :
    stepWithHandlers (withLbHandler identityHandlers) s = some (lbHandler s) :=
  stepWithLbHandler identityHandlers s h


example :
    let s := stateAtZero Programmable.regsForSbLow8 Programmable.sbLow8StoreMem
    sbRegistersValid s = true := by
  native_decide

example :
    let s := stateAtZero Programmable.regsForSbLow8 Programmable.sbLow8StoreMem
    (sbHandler s).status = .running := by
  native_decide

example :
    let s := stateAtZero Programmable.regsForSbLow8 Programmable.sbLow8StoreMem
    (sbHandler s).pc = 4#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.regsForSbLow8 Programmable.sbLow8StoreMem
    Programmable.readReg (sbHandler s).regs 1#3 = 0x123456ab#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.regsForSbLow8 Programmable.sbLow8StoreMem
    (sbHandler s).mem 20#32 = 0xab#8 := by
  native_decide

example :
    let s := stateAtZero Programmable.regsForSbLow8 Programmable.sbNegativeOffsetMem
    (sbHandler s).mem 19#32 = 0xab#8 := by
  native_decide

example :
    let s := stateAtZero Programmable.regsForSbWraparound Programmable.sbWraparoundAddrMem
    (sbHandler s).mem 0#32 = 0xab#8 := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.sbLow8StoreMem
    (sbHandler s).mem 20#32 = 0#8 := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.sbInvalidRegisterMem
    sbRegistersValid s = false := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.sbInvalidRegisterMem
    (sbHandler s).status = .stuck .invalidRegister := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.sbLow8StoreMem
    dispatchCase s = .handler .sb := by
  native_decide

example (s : State) (h : dispatchCase s = .handler .sb) :
    stepWithHandlers (withSbHandler identityHandlers) s = some (sbHandler s) :=
  stepWithSbHandler identityHandlers s h


example :
    let s := stateAtZero Programmable.zeroRegs Programmable.addiFortyOneMem
    addiRegistersValid s = true := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.addiFortyOneMem
    (addiHandler s).status = .running := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.addiFortyOneMem
    (addiHandler s).pc = 4#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.addiFortyOneMem
    Programmable.readReg (addiHandler s).regs 1#3 = 41#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.addiMinusOneMem
    Programmable.readReg (addiHandler s).regs 1#3 = 0xffffffff#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.addiX0DestinationMem
    Programmable.readReg (addiHandler s).regs Programmable.x0 = 0#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.regsX1One Programmable.addiDecrementMem
    Programmable.readReg (addiHandler s).regs 1#3 = 0#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.addiFortyOneMem
    (addiHandler s).mem 0#32 = Programmable.addiOpcode := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.addiInvalidRegisterMem
    addiRegistersValid s = false := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.addiInvalidRegisterMem
    (addiHandler s).status = .stuck .invalidRegister := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.addiFortyOneMem
    dispatchCase s = .handler .addi := by
  native_decide

example (s : State) (h : dispatchCase s = .handler .addi) :
    stepWithHandlers (withAddiHandler identityHandlers) s = some (addiHandler s) :=
  stepWithAddiHandler identityHandlers s h


example :
    let s := stateAtZero Programmable.regsForAddSimple Programmable.addSimpleMem
    addRegistersValid s = true := by
  native_decide

example :
    let s := stateAtZero Programmable.regsForAddSimple Programmable.addSimpleMem
    (addHandler s).status = .running := by
  native_decide

example :
    let s := stateAtZero Programmable.regsForAddSimple Programmable.addSimpleMem
    (addHandler s).pc = 4#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.regsForAddSimple Programmable.addSimpleMem
    Programmable.readReg (addHandler s).regs 3#3 = 42#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.regsForAddSimple Programmable.addX0DestinationMem
    Programmable.readReg (addHandler s).regs Programmable.x0 = 0#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.regsForAddSimple Programmable.addX0DestinationMem
    Programmable.readReg (addHandler s).regs 1#3 = 10#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.regsForAddWraparound Programmable.addWraparoundMem
    Programmable.readReg (addHandler s).regs 1#3 = 0#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.regsForAddSimple Programmable.addSimpleMem
    (addHandler s).mem 0#32 = Programmable.addOpcode := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.addInvalidRegisterMem
    addRegistersValid s = false := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.addInvalidRegisterMem
    (addHandler s).status = .stuck .invalidRegister := by
  native_decide

example :
    let s := stateAtZero Programmable.regsForAddSimple Programmable.addSimpleMem
    dispatchCase s = .handler .add := by
  native_decide

example (s : State) (h : dispatchCase s = .handler .add) :
    stepWithHandlers (withAddHandler identityHandlers) s = some (addHandler s) :=
  stepWithAddHandler identityHandlers s h


example :
    let s := stateAtZero Programmable.regsBeqEqual Programmable.beqTakenMem
    beqRegistersValid s = true := by
  native_decide

example :
    let s := stateAtZero Programmable.regsBeqEqual Programmable.beqTakenMem
    (beqHandler s).status = .running := by
  native_decide

example :
    let s := stateAtZero Programmable.regsBeqEqual Programmable.beqTakenMem
    (beqHandler s).pc = 8#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.regsBeqUnequal Programmable.beqMisalignedTargetMem
    (beqHandler s).status = .running := by
  native_decide

example :
    let s := stateAtZero Programmable.regsBeqUnequal Programmable.beqMisalignedTargetMem
    (beqHandler s).pc = 4#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.regsBeqEqual Programmable.beqMisalignedTargetMem
    (beqHandler s).status = .stuck .misalignedTarget := by
  native_decide

example :
    let s := { stateAtZero Programmable.regsBeqEqual Programmable.beqNegativeOffsetMem with pc := 4#32 }
    (beqHandler s).pc = 0#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.regsBeqEqual Programmable.beqTakenMem
    Programmable.readReg (beqHandler s).regs 1#3 = 7#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.regsBeqEqual Programmable.beqTakenMem
    Programmable.readReg (beqHandler s).regs 2#3 = 7#32 := by
  native_decide

example :
    let s := stateAtZero Programmable.regsBeqEqual Programmable.beqTakenMem
    (beqHandler s).mem 0#32 = Programmable.beqOpcode := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.beqInvalidRegisterMem
    beqRegistersValid s = false := by
  native_decide

example :
    let s := stateAtZero Programmable.zeroRegs Programmable.beqInvalidRegisterMem
    (beqHandler s).status = .stuck .invalidRegister := by
  native_decide

example :
    let s := stateAtZero Programmable.regsBeqEqual Programmable.beqTakenMem
    dispatchCase s = .handler .beq := by
  native_decide

example (s : State) (h : dispatchCase s = .handler .beq) :
    stepWithHandlers (withBeqHandler identityHandlers) s = some (beqHandler s) :=
  stepWithBeqHandler identityHandlers s h

end Concrete
end Programmable
end TinyMemory
end Examples

end QfAbv
end LTS
end Ghot
