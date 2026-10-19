import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Runner
import Ghot.QfAbv.Eval.Fast

namespace Ghot
namespace LTS
namespace QfAbv

open _root_.Ghot.QfAbv

namespace Examples
namespace TinyMemory
namespace Programmable
namespace RunnerFast

/-- Fast runtime configuration for the programmable TinyMemory STS.

The control carrier is unchanged. Only the QF_ABV environment is represented by
`FastEnv`; projecting with `toConfig` recovers the old reference configuration. -/
structure FastConfig (Γsrc : Ctx) where
  control : Status
  env : _root_.Ghot.QfAbv.Fast.FastEnv Γsrc Γ

namespace FastConfig

/-- Project a fast runtime configuration to the existing reference config. -/
def toConfig {Γsrc : Ctx} (cfg : FastConfig Γsrc) : Config Status Γ :=
  { control := cfg.control, env := _root_.Ghot.QfAbv.Fast.FastEnv.toEnv cfg.env }

/-- Source/provenance soundness for the fast environment inside a config. -/
def SourceSound {Γsrc : Ctx} (srcEnv : Env Γsrc) (cfg : FastConfig Γsrc) : Prop :=
  _root_.Ghot.QfAbv.Fast.FastEnv.Sound srcEnv cfg.env

end FastConfig

/-- Fast executable view of enabled edges. This still iterates the existing
`C.transAt` transition bucket; only guard evaluation uses the fast evaluator. -/
def enabledTransitions {Γsrc : Ctx} (cfg : FastConfig Γsrc) : List (SymbolicTransition Status Γ) :=
  (C.transAt cfg.control).filter fun t =>
    _root_.Ghot.QfAbv.Fast.Eval.evalBool cfg.env t.label.guard

/-- Fast enabled-edge filtering projects to the existing reference filter. -/
theorem enabledTransitions_eq {Γsrc : Ctx} (cfg : FastConfig Γsrc) :
    enabledTransitions cfg = Programmable.enabledTransitions cfg.toConfig := by
  unfold enabledTransitions Programmable.enabledTransitions FastConfig.toConfig
  apply List.filter_congr
  intro t _
  have hguard := _root_.Ghot.QfAbv.Fast.DenoteEq.to_eq
    (_root_.Ghot.QfAbv.Fast.Eval.eval_exec_sound cfg.env t.label.guard)
  simpa [_root_.Ghot.QfAbv.Fast.Eval.evalBool, Eval.evalBool,
    _root_.Ghot.QfAbv.Fast.FastVal.denote,
    _root_.Ghot.QfAbv.Fast.FastDenote.denote] using hguard

/-- Apply the selected symbolic transition with the fast update evaluator. -/
def nextConfig {Γsrc : Ctx} (t : SymbolicTransition Status Γ)
    (cfg : FastConfig Γsrc) : FastConfig Γsrc :=
  { control := t.tgt.getD cfg.control
    env := _root_.Ghot.QfAbv.Fast.Eval.evalUpdate cfg.env t.label.update }

/-- Fast transition application projects to the existing `nextConfig`. -/
theorem nextConfig_eq {Γsrc : Ctx} (t : SymbolicTransition Status Γ)
    (cfg : FastConfig Γsrc) :
    (nextConfig t cfg).toConfig = t.nextConfig cfg.toConfig := by
  unfold nextConfig FastConfig.toConfig SymbolicTransition.nextConfig
  simp [_root_.Ghot.QfAbv.Fast.Eval.evalUpdate_toEnv]

inductive StepResult (Γsrc : Ctx) where
  | terminalHalted
  | terminalStuck (reason : StuckReason)
  | stepped (transition : SymbolicTransition Status Γ) (next : FastConfig Γsrc)
  | noEnabled
  | ambiguous (enabled : List (SymbolicTransition Status Γ))

namespace StepResult

/-- Project a fast step result to the existing reference step-result shape. -/
def toReference {Γsrc : Ctx} : StepResult Γsrc → Runner.StepResult
  | .terminalHalted => .terminalHalted
  | .terminalStuck reason => .terminalStuck reason
  | .stepped transition next => .stepped transition next.toConfig
  | .noEnabled => .noEnabled
  | .ambiguous enabled => .ambiguous enabled

end StepResult

/-- One fast step of the existing programmable STS. This does not dispatch on
opcodes; it evaluates the existing transition guards and updates. -/
def step {Γsrc : Ctx} (cfg : FastConfig Γsrc) : StepResult Γsrc :=
  match cfg.control with
  | .halted => .terminalHalted
  | .stuck reason => .terminalStuck reason
  | .running =>
      let enabled := enabledTransitions cfg
      match enabled with
      | [] => .noEnabled
      | t :: _ => .stepped t (nextConfig t cfg)

/-- One fast step projects exactly to the existing reference runner step. -/
theorem step_eq {Γsrc : Ctx} (cfg : FastConfig Γsrc) :
    (step cfg).toReference = Runner.step cfg.toConfig := by
  unfold step Runner.step
  cases hctrl : cfg.control with
  | halted => simp [FastConfig.toConfig, hctrl, StepResult.toReference]
  | stuck reason => simp [FastConfig.toConfig, hctrl, StepResult.toReference]
  | running =>
      simp [FastConfig.toConfig, hctrl]
      rw [enabledTransitions_eq cfg]
      cases henabled : Programmable.enabledTransitions cfg.toConfig with
      | nil =>
          have henabled' :
              Programmable.enabledTransitions { control := Status.running, env := cfg.env.toEnv } = [] := by
            simpa [FastConfig.toConfig, hctrl] using henabled
          simp [henabled', StepResult.toReference]
      | cons t rest =>
          have henabled' :
              Programmable.enabledTransitions { control := Status.running, env := cfg.env.toEnv } = t :: rest := by
            simpa [FastConfig.toConfig, hctrl] using henabled
          simp [henabled', StepResult.toReference]
          change (nextConfig t cfg).toConfig =
            t.nextConfig { control := Status.running, env := cfg.env.toEnv }
          rw [nextConfig_eq]
          simp [FastConfig.toConfig, hctrl]

inductive RunOutcome (Γsrc : Ctx) where
  | halted (steps : Nat) (final : FastConfig Γsrc)
  | stuck (reason : StuckReason) (steps : Nat) (final : FastConfig Γsrc)
  | fuelExhausted (steps : Nat) (final : FastConfig Γsrc)
  | noEnabled (steps : Nat) (final : FastConfig Γsrc)
  | ambiguous (steps : Nat) (enabled : List (SymbolicTransition Status Γ)) (final : FastConfig Γsrc)

namespace RunOutcome

/-- Project a fast run outcome to the existing reference run outcome. -/
def toReference {Γsrc : Ctx} : RunOutcome Γsrc → Runner.RunOutcome
  | .halted steps final => .halted steps final.toConfig
  | .stuck reason steps final => .stuck reason steps final.toConfig
  | .fuelExhausted steps final => .fuelExhausted steps final.toConfig
  | .noEnabled steps final => .noEnabled steps final.toConfig
  | .ambiguous steps enabled final => .ambiguous steps enabled final.toConfig

end RunOutcome

/-- Fast run loop over the same STS, with fuel accounting matching
`Runner.runLoop`. -/
def runLoop : Nat → Nat → FastConfig Γsrc → RunOutcome Γsrc
  | fuel, steps, cfg =>
      match step cfg with
      | .terminalHalted => .halted steps cfg
      | .terminalStuck reason => .stuck reason steps cfg
      | .noEnabled => .noEnabled steps cfg
      | .ambiguous enabled => .ambiguous steps enabled cfg
      | .stepped _ next =>
          match fuel with
          | 0 => .fuelExhausted steps cfg
          | fuel' + 1 => runLoop fuel' (steps + 1) next

/-- Fast run-loop projection equality. This is the load-bearing theorem for
transporting `HostRunsSlice`-style witnesses: after projecting fast configs,
the whole `RunOutcome` is literally the reference runner outcome. -/
theorem runLoop_eq {Γsrc : Ctx} :
    (fuel steps : Nat) → (cfg : FastConfig Γsrc) →
    (runLoop fuel steps cfg).toReference = Runner.runLoop fuel steps cfg.toConfig
  | fuel, steps, cfg => by
      unfold runLoop Runner.runLoop
      have hstep := step_eq cfg
      rw [← hstep]
      cases hfast : step cfg with
      | terminalHalted =>
          simp [StepResult.toReference, RunOutcome.toReference]
      | terminalStuck reason =>
          simp [StepResult.toReference, RunOutcome.toReference]
      | noEnabled =>
          simp [StepResult.toReference, RunOutcome.toReference]
      | ambiguous enabled =>
          simp [StepResult.toReference, RunOutcome.toReference]
      | stepped transition next =>
          cases fuel with
          | zero => simp [StepResult.toReference, RunOutcome.toReference]
          | succ fuel' =>
              exact runLoop_eq fuel' (steps + 1) next

namespace LoaderFast

open Loader

abbrev ClosedFastVal (s : TermSort) := _root_.Ghot.QfAbv.Fast.FastVal [] s

def bvSource {w : Nat} (value : BitVec w) : Expr [] (.bv w) :=
  Expr.bvLit w value.toNat

theorem eval_bvSource {w : Nat} (value : BitVec w) :
    Eval.eval Env.nil (bvSource value) = value := by
  unfold bvSource
  simp [Eval.eval]

def pcVal (entry : Addr) : ClosedFastVal (.bv addrWidth) :=
  { source := bvSource entry, exec := entry }

def zeroMemVal : ClosedFastVal (.array addrWidth byteWidth) :=
  { source := Expr.constArray addrWidth byteWidth (bvSource 0#8)
    exec := ArrayValue.const 0#8 }

def zeroRegsVal : ClosedFastVal (.array regIndexWidth wordWidth) :=
  { source := Expr.constArray regIndexWidth wordWidth (bvSource 0#32)
    exec := ArrayValue.const 0#32 }

def storeMemVal (mem : ClosedFastVal (.array addrWidth byteWidth))
    (addr : Addr) (value : Byte) : ClosedFastVal (.array addrWidth byteWidth) :=
  { source := _root_.Ghot.QfAbv.Fast.Simplify.store addrWidth byteWidth
      mem.source (bvSource addr) (bvSource value)
    exec := ArrayValue.store mem.exec addr value }

def writeRegVal (regs : ClosedFastVal (.array regIndexWidth wordWidth))
    (reg : RegIndex) (value : Word) : ClosedFastVal (.array regIndexWidth wordWidth) :=
  if reg = x0 then
    regs
  else
    { source := _root_.Ghot.QfAbv.Fast.Simplify.store regIndexWidth wordWidth
        regs.source (bvSource reg) (bvSource value)
      exec := ArrayValue.store regs.exec reg value }

def writeBytesVal (mem : ClosedFastVal (.array addrWidth byteWidth))
    (base : Addr) : List Byte → Nat → ClosedFastVal (.array addrWidth byteWidth)
  | [], _ => mem
  | byte :: rest, offset =>
      let mem' := storeMemVal mem (Loader.byteAddr base offset) byte
      writeBytesVal mem' base rest (offset + 1)

def applyDataOverridesVal (mem : ClosedFastVal (.array addrWidth byteWidth))
    (data : List DataOverride) : ClosedFastVal (.array addrWidth byteWidth) :=
  data.foldl (fun m d => storeMemVal m d.addr d.value) mem

def applyRegOverridesVal (regs : ClosedFastVal (.array regIndexWidth wordWidth))
    (overrides : List RegOverride) : ClosedFastVal (.array regIndexWidth wordWidth) :=
  overrides.foldl (fun rs r => writeRegVal rs r.reg r.value) regs

theorem zeroMemVal_denote :
    _root_.Ghot.QfAbv.Fast.FastVal.denote zeroMemVal = zeroMem := by
  funext addr
  simp [zeroMemVal, zeroMem, _root_.Ghot.QfAbv.Fast.FastVal.denote,
    _root_.Ghot.QfAbv.Fast.FastDenote.denote, ArrayValue.denote, ArrayValue.select_const]

theorem zeroRegsVal_denote :
    _root_.Ghot.QfAbv.Fast.FastVal.denote zeroRegsVal = zeroRegs := by
  funext reg
  simp [zeroRegsVal, zeroRegs, _root_.Ghot.QfAbv.Fast.FastVal.denote,
    _root_.Ghot.QfAbv.Fast.FastDenote.denote, ArrayValue.denote, ArrayValue.select_const]

theorem storeMemVal_denote (mem : ClosedFastVal (.array addrWidth byteWidth))
    (addr : Addr) (value : Byte) :
    _root_.Ghot.QfAbv.Fast.FastVal.denote (storeMemVal mem addr value) =
      Eval.memStore (_root_.Ghot.QfAbv.Fast.FastVal.denote mem) addr value := by
  unfold storeMemVal
  change ArrayValue.denote (ArrayValue.store mem.exec addr value) =
    Eval.memStore (_root_.Ghot.QfAbv.Fast.FastVal.denote mem) addr value
  rw [ArrayValue.denote_store]
  rfl

theorem writeRegVal_denote (regs : ClosedFastVal (.array regIndexWidth wordWidth))
    (reg : RegIndex) (value : Word) :
    _root_.Ghot.QfAbv.Fast.FastVal.denote (writeRegVal regs reg value) =
      writeReg (_root_.Ghot.QfAbv.Fast.FastVal.denote regs) reg value := by
  unfold writeRegVal writeReg
  by_cases h : reg = x0
  · simp [h]
  · simp [h]
    change ArrayValue.denote (ArrayValue.store regs.exec reg value) =
      Eval.memStore (_root_.Ghot.QfAbv.Fast.FastVal.denote regs) reg value
    rw [ArrayValue.denote_store]
    rfl

theorem writeBytesVal_denote (mem : ClosedFastVal (.array addrWidth byteWidth))
    (base : Addr) : (bytes : List Byte) → (offset : Nat) →
    _root_.Ghot.QfAbv.Fast.FastVal.denote (writeBytesVal mem base bytes offset) =
      Loader.writeBytes (_root_.Ghot.QfAbv.Fast.FastVal.denote mem) base bytes offset
  | [], _ => rfl
  | byte :: rest, offset => by
      simp [writeBytesVal, Loader.writeBytes]
      rw [writeBytesVal_denote (storeMemVal mem (Loader.byteAddr base offset) byte) base rest (offset + 1)]
      rw [storeMemVal_denote]

theorem applyDataOverridesVal_denote
    (mem : ClosedFastVal (.array addrWidth byteWidth)) : (data : List DataOverride) →
    _root_.Ghot.QfAbv.Fast.FastVal.denote (applyDataOverridesVal mem data) =
      Loader.applyDataOverrides (_root_.Ghot.QfAbv.Fast.FastVal.denote mem) data
  | [] => rfl
  | d :: rest => by
      simp [applyDataOverridesVal, Loader.applyDataOverrides]
      change _root_.Ghot.QfAbv.Fast.FastVal.denote
          (applyDataOverridesVal (storeMemVal mem d.addr d.value) rest) =
        Loader.applyDataOverrides (Eval.memStore (_root_.Ghot.QfAbv.Fast.FastVal.denote mem)
          d.addr d.value) rest
      rw [applyDataOverridesVal_denote (storeMemVal mem d.addr d.value) rest]
      rw [storeMemVal_denote]

theorem applyRegOverridesVal_denote
    (regs : ClosedFastVal (.array regIndexWidth wordWidth)) : (overrides : List RegOverride) →
    _root_.Ghot.QfAbv.Fast.FastVal.denote (applyRegOverridesVal regs overrides) =
      Loader.applyRegOverrides (_root_.Ghot.QfAbv.Fast.FastVal.denote regs) overrides
  | [] => rfl
  | r :: rest => by
      simp [applyRegOverridesVal, Loader.applyRegOverrides]
      change _root_.Ghot.QfAbv.Fast.FastVal.denote
          (applyRegOverridesVal (writeRegVal regs r.reg r.value) rest) =
        Loader.applyRegOverrides (writeReg (_root_.Ghot.QfAbv.Fast.FastVal.denote regs)
          r.reg r.value) rest
      rw [applyRegOverridesVal_denote (writeRegVal regs r.reg r.value) rest]
      rw [writeRegVal_denote]

/-- Fast loaded-program state before execution. Sources are closed; the runtime
arrays are hash-backed. -/
structure LoadedProgram where
  entry : Addr
  regs : ClosedFastVal (.array regIndexWidth wordWidth)
  mem : ClosedFastVal (.array addrWidth byteWidth)
  programByteCount : Nat

namespace LoadedProgram

def config (program : LoadedProgram) : FastConfig [] :=
  { control := .running
    env :=
      _root_.Ghot.QfAbv.Fast.FastEnv.extend (d := pcDecl) (pcVal program.entry)
        (_root_.Ghot.QfAbv.Fast.FastEnv.extend (d := regsDecl) program.regs
          (_root_.Ghot.QfAbv.Fast.FastEnv.extend (d := memDecl) program.mem
            _root_.Ghot.QfAbv.Fast.FastEnv.nil)) }

theorem config_toConfig (program : LoadedProgram) :
    program.config.toConfig =
      configAt .running program.entry
        (_root_.Ghot.QfAbv.Fast.FastVal.denote program.regs)
        (_root_.Ghot.QfAbv.Fast.FastVal.denote program.mem) := by
  rfl

end LoadedProgram

def buildLoaded (bytes : List Byte) (opts : LoadOptions) : LoadedProgram :=
  { entry := opts.entry
    regs := applyRegOverridesVal zeroRegsVal opts.regs
    mem := applyDataOverridesVal (writeBytesVal zeroMemVal opts.base bytes 0) opts.data
    programByteCount := bytes.length }

/-- Fast loader for raw bytes. It mirrors `Loader.loadBytes` branching, but it
constructs closed-source `FastVal` maps directly rather than running the old
function-array loader and converting afterward. -/
def loadBytes (bytes : List Byte) (opts : LoadOptions := {}) : Except LoaderError LoadedProgram :=
  let entry := opts.entry
  if !pcAligned entry then
    .error (.misalignedEntry entry)
  else
    let code := Loader.codeAddresses opts.base bytes.length
    match Loader.firstOverlap? code opts.data with
    | some addr =>
        if opts.allowCodeDataOverlap then
          .ok (buildLoaded bytes opts)
        else
          .error (.codeDataOverlap addr)
    | none => .ok (buildLoaded bytes opts)

def toReferenceResult : Except LoaderError LoadedProgram → Except LoaderError (Config Status Γ)
  | .error err => .error err
  | .ok loaded => .ok loaded.config.toConfig

theorem buildLoaded_config_toConfig (bytes : List Byte) (opts : LoadOptions) :
    (buildLoaded bytes opts).config.toConfig =
      (Loader.LoadedProgram.config
        { entry := opts.entry
          regs := Loader.applyRegOverrides zeroRegs opts.regs
          mem := Loader.applyDataOverrides (Loader.writeBytes zeroMem opts.base bytes 0) opts.data
          programByteCount := bytes.length }) := by
  unfold buildLoaded Loader.LoadedProgram.config
  rw [LoadedProgram.config_toConfig]
  simp [configAt]
  rw [applyRegOverridesVal_denote]
  rw [applyDataOverridesVal_denote]
  rw [writeBytesVal_denote]
  rw [zeroRegsVal_denote]
  rw [zeroMemVal_denote]

theorem loadBytes_toReference (bytes : List Byte) (opts : LoadOptions := {}) :
    toReferenceResult (loadBytes bytes opts) =
      match Loader.loadBytes bytes opts with
      | .error err => .error err
      | .ok loaded => .ok loaded.config := by
  unfold loadBytes Loader.loadBytes toReferenceResult
  by_cases hentry : !pcAligned opts.entry
  · simp [hentry]
  · simp [hentry]
    cases hoverlap : Loader.firstOverlap? (Loader.codeAddresses opts.base bytes.length) opts.data with
    | none =>
        simp [buildLoaded_config_toConfig]
    | some addr =>
        by_cases hallow : opts.allowCodeDataOverlap
        · simp [hallow, buildLoaded_config_toConfig]
        · simp [hallow]

end LoaderFast

open LoaderFast

/-- Run an already-fast-loaded program and project the result to the existing
reference `RunOutcome` type. -/
def runLoaded (loaded : LoaderFast.LoadedProgram) (maxSteps : Nat) : Runner.RunOutcome :=
  (runLoop maxSteps 0 loaded.config).toReference

def runBytes (bytes : List Byte) (opts : Loader.LoadOptions := {}) (maxSteps : Nat) : Runner.RunOutcome :=
  match LoaderFast.loadBytes bytes opts with
  | .error err => .loadError (.loader err)
  | .ok loaded => runLoaded loaded maxSteps

def runSource (source : String) (opts : Loader.LoadOptions := {}) (maxSteps : Nat) : Runner.RunOutcome :=
  match Asm.assembleProgram source with
  | .error err => .loadError (.asm err)
  | .ok bytes => runBytes bytes opts maxSteps

theorem runLoaded_eq (loaded : LoaderFast.LoadedProgram) (maxSteps : Nat) :
    runLoaded loaded maxSteps = Runner.runLoop maxSteps 0 loaded.config.toConfig := by
  unfold runLoaded
  exact runLoop_eq maxSteps 0 loaded.config

theorem runBytes_eq (bytes : List Byte) (opts : Loader.LoadOptions := {}) (maxSteps : Nat) :
    runBytes bytes opts maxSteps = Runner.runBytes bytes opts maxSteps := by
  have hload := LoaderFast.loadBytes_toReference bytes opts
  unfold LoaderFast.toReferenceResult at hload
  unfold runBytes Runner.runBytes
  cases hfast : LoaderFast.loadBytes bytes opts with
  | error fastErr =>
      cases href : Loader.loadBytes bytes opts with
      | error refErr => simp [hfast, href] at hload ⊢; exact hload
      | ok refLoaded => simp [hfast, href] at hload
  | ok fastLoaded =>
      cases href : Loader.loadBytes bytes opts with
      | error refErr => simp [hfast, href] at hload
      | ok refLoaded =>
          simp [hfast, href] at hload ⊢
          rw [runLoaded_eq]
          rw [hload]
          rfl

theorem runSource_eq (source : String) (opts : Loader.LoadOptions := {}) (maxSteps : Nat) :
    runSource source opts maxSteps = Runner.runSource source opts maxSteps := by
  unfold runSource Runner.runSource
  cases Asm.assembleProgram source with
  | error err => rfl
  | ok bytes => exact runBytes_eq bytes opts maxSteps

end RunnerFast
end Programmable
end TinyMemory
end Examples

end QfAbv
end LTS
end Ghot
