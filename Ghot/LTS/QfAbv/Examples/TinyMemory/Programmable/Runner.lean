import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Loader
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm

/-!
Concrete runner for programmable TinyMemory.

The runner delegates execution to the authoritative symbolic transition system
from `Programmable.lean`: it selects enabled transitions with
`enabledTransitions` and computes next states only with `t.nextConfig cfg`.
-/

namespace Ghot
namespace LTS
namespace QfAbv

open _root_.Ghot.QfAbv

namespace Examples
namespace TinyMemory
namespace Programmable
namespace Runner

open Loader

inductive ProgramError where
  | asm (error : Asm.AsmError)
  | loader (error : LoaderError)
  deriving DecidableEq, Repr

inductive StepResult where
  | terminalHalted
  | terminalStuck (reason : StuckReason)
  | stepped (transition : SymbolicTransition Status Γ) (next : Config Status Γ)
  | noEnabled
  | ambiguous (enabled : List (SymbolicTransition Status Γ))

inductive RunOutcome where
  | halted (steps : Nat) (final : Config Status Γ)
  | stuck (reason : StuckReason) (steps : Nat) (final : Config Status Γ)
  | fuelExhausted (steps : Nat) (final : Config Status Γ)
  | noEnabled (steps : Nat) (final : Config Status Γ)
  | ambiguous (steps : Nat) (enabled : List (SymbolicTransition Status Γ)) (final : Config Status Γ)
  | loadError (error : ProgramError)

/-- One concrete step of the authoritative programmable STS.

For a unique enabled transition `t`, the next configuration is exactly
`t.nextConfig cfg`; this function does not reconstruct architectural state from
opcodes, mnemonics, or transition identity. The core `enabled_unique` theorem is
the trust basis that makes any nonempty enabled list semantically unique for
this STS-backed runner. -/
def step (cfg : Config Status Γ) : StepResult :=
  match cfg.control with
  | .halted => .terminalHalted
  | .stuck reason => .terminalStuck reason
  | .running =>
      let enabled := enabledTransitions cfg
      match enabled with
      | [] => .noEnabled
      | t :: _ => .stepped t (t.nextConfig cfg)

/-- Trust-boundary theorem: every stepped result uses the selected transition's
own `nextConfig` application. -/
theorem step_stepped_nextConfig (cfg : Config Status Γ)
    (t : SymbolicTransition Status Γ) (next : Config Status Γ)
    (h : step cfg = .stepped t next) : next = t.nextConfig cfg := by
  unfold step at h
  cases hctrl : cfg.control with
  | running =>
      simp [hctrl] at h
      cases henabled : enabledTransitions cfg with
      | nil => simp [henabled] at h
      | cons head tail =>
          simp [henabled] at h
          rcases h with ⟨ht, hn⟩
          subst t
          exact hn.symm
  | halted => simp [hctrl] at h
  | stuck reason => simp [hctrl] at h

/-- The programmable runner never reports runtime ambiguity. Terminal states are
classified from control, and running states either have no enabled transition or
step through the enabled STS edge. -/
theorem step_ambiguity_unreachable (cfg : Config Status Γ)
    (enabled : List (SymbolicTransition Status Γ)) :
    step cfg ≠ .ambiguous enabled := by
  intro h
  unfold step at h
  cases hctrl : cfg.control with
  | running =>
      simp [hctrl] at h
      cases henabled : enabledTransitions cfg <;> simp [henabled] at h
  | halted => simp [hctrl] at h
  | stuck reason => simp [hctrl] at h

def runLoop : Nat → Nat → Config Status Γ → RunOutcome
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

/-- Every authoritative STS edge is the unique edge selected by the executable
runner step. -/
theorem step_eq_stepped_of_C_step
    {cfg cfg' : Config Status Γ} {tr : SymbolicTransition Status Γ}
    (hstep : C.toLTS.Tr cfg tr cfg') :
    step cfg = .stepped tr cfg' := by
  rcases hstep with ⟨hmem, _hsrc, hguard, hnext⟩
  cases cfg with
  | mk control env =>
      cases control with
      | running =>
          have henabled : tr ∈ enabledTransitions { control := .running, env := env } := by
            simp only [enabledTransitions, List.mem_filter]
            exact ⟨hmem, by simpa [Eval.evalBool] using hguard⟩
          cases hlist : enabledTransitions { control := .running, env := env } with
          | nil => simp [hlist] at henabled
          | cons head tail =>
              have hhead : head ∈ enabledTransitions { control := .running, env := env } := by
                simp [hlist]
              have heq : head = tr := enabled_unique hhead henabled
              subst head
              have hnextLegacy :
                  tr.nextConfig { control := .running, env := env } = cfg' := by
                simpa only [C_edgeSemantics,
                  SymbolicTransition.edgeSemantics_nextConfig] using hnext
              simp [step, hlist, hnextLegacy]
      | halted => simp [C] at hmem
      | stuck reason => simp [C] at hmem

/-- A finite authoritative trace ending in host HALT is reproduced by the
executable runner. The trace length includes the transition that executes the
final host `HALT`; observing the halted endpoint consumes no additional fuel. -/
theorem runLoop_eq_halted_of_isTrace_halted_start
    {cfg cfg' : Config Status Γ}
    {labels : List (SymbolicTransition Status Γ)}
    (htrace : C.toLTS.IsTrace cfg labels cfg')
    (hhalted : cfg'.control = .halted)
    {fuel start : Nat} (hfuel : labels.length ≤ fuel) :
    runLoop fuel start cfg = .halted (start + labels.length) cfg' := by
  induction htrace generalizing fuel start with
  | nil =>
      simp [runLoop, step, hhalted]
  | cons label labels hstep _ ih =>
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          have htailFuel : labels.length ≤ fuel := by
            simpa using hfuel
          rw [runLoop, step_eq_stepped_of_C_step hstep]
          simp only
          have htail := ih hhalted (fuel := fuel) (start := start + 1) htailFuel
          rw [htail]
          simp only [List.length_cons, Nat.add_assoc, Nat.add_comm]

/-- Increasing fuel cannot change an already established halted runner result. -/
theorem runLoop_halted_mono_fuel
    {fuel fuel' start steps : Nat} {cfg final : Config Status Γ}
    (hrun : runLoop fuel start cfg = .halted steps final)
    (hle : fuel ≤ fuel') :
    runLoop fuel' start cfg = .halted steps final := by
  induction fuel generalizing fuel' start cfg steps final with
  | zero =>
      cases hstep : step cfg with
      | terminalHalted =>
          have heq : (.halted start cfg : RunOutcome) = .halted steps final := by
            simpa [runLoop, hstep] using hrun
          cases heq
          simp [runLoop, hstep]
      | terminalStuck reason => simp [runLoop, hstep] at hrun
      | stepped tr next => simp [runLoop, hstep] at hrun
      | noEnabled => simp [runLoop, hstep] at hrun
      | ambiguous enabled => simp [runLoop, hstep] at hrun
  | succ fuel ih =>
      cases hstep : step cfg with
      | terminalHalted =>
          have heq : (.halted start cfg : RunOutcome) = .halted steps final := by
            simpa [runLoop, hstep] using hrun
          cases heq
          simp [runLoop, hstep]
      | terminalStuck reason => simp [runLoop, hstep] at hrun
      | stepped tr next =>
          have htail : runLoop fuel (start + 1) next = .halted steps final := by
            rw [runLoop, hstep] at hrun
            simpa only using hrun
          cases fuel' with
          | zero => omega
          | succ fuel' =>
              rw [runLoop, hstep]
              exact ih htail (by omega)
      | noEnabled => simp [runLoop, hstep] at hrun
      | ambiguous enabled => simp [runLoop, hstep] at hrun

/-- A halted run's reported counter lies between its initial counter and the
initial counter plus available fuel. -/
theorem runLoop_halted_steps_bounds
    {fuel start steps : Nat} {cfg final : Config Status Γ}
    (hrun : runLoop fuel start cfg = .halted steps final) :
    start ≤ steps ∧ steps ≤ start + fuel := by
  induction fuel generalizing start cfg steps final with
  | zero =>
      cases hstep : step cfg with
      | terminalHalted =>
          have heq : (.halted start cfg : RunOutcome) = .halted steps final := by
            simpa [runLoop, hstep] using hrun
          cases heq
          simp
      | terminalStuck reason => simp [runLoop, hstep] at hrun
      | stepped tr next => simp [runLoop, hstep] at hrun
      | noEnabled => simp [runLoop, hstep] at hrun
      | ambiguous enabled => simp [runLoop, hstep] at hrun
  | succ fuel ih =>
      cases hstep : step cfg with
      | terminalHalted =>
          have heq : (.halted start cfg : RunOutcome) = .halted steps final := by
            simpa [runLoop, hstep] using hrun
          cases heq
          simp
      | terminalStuck reason => simp [runLoop, hstep] at hrun
      | stepped tr next =>
          have htail : runLoop fuel (start + 1) next = .halted steps final := by
            rw [runLoop, hstep] at hrun
            simpa only using hrun
          have hbounds := ih htail
          omega
      | noEnabled => simp [runLoop, hstep] at hrun
      | ambiguous enabled => simp [runLoop, hstep] at hrun

def runLoaded (loaded : LoadedProgram) (maxSteps : Nat) : RunOutcome :=
  runLoop maxSteps 0 loaded.config

def runBytes (bytes : List Byte) (opts : LoadOptions := {}) (maxSteps : Nat) : RunOutcome :=
  match loadBytes bytes opts with
  | .error err => .loadError (.loader err)
  | .ok loaded => runLoaded loaded maxSteps

def runSource (source : String) (opts : LoadOptions := {}) (maxSteps : Nat) : RunOutcome :=
  match Asm.assembleProgram source with
  | .error err => .loadError (.asm err)
  | .ok bytes => runBytes bytes opts maxSteps

def configPc (cfg : Config Status Γ) : Addr :=
  Env.lookup cfg.env pcVar

def configRegs (cfg : Config Status Γ) : Regs :=
  Env.lookup cfg.env regsVar

def configMem (cfg : Config Status Γ) : Mem :=
  Env.lookup cfg.env memVar

example (cfg : Config Status Γ) (t : SymbolicTransition Status Γ) (next : Config Status Γ)
    (h : step cfg = .stepped t next) : next = t.nextConfig cfg :=
  step_stepped_nextConfig cfg t next h

example :
    (
    match runSource "HALT" {} 4 with
    | .halted 1 final => decide (final.control = .halted)
    | _ => false) = true := by
  native_decide

example :
    (
    match runSource "ADDI x1, x0, 1\nHALT" {} 4 with
    | .halted 2 final => decide (readReg (configRegs final) 1#3 = 1#32)
    | _ => false) = true := by
  native_decide

example :
    (
    match runBytes [0xff#8, 0#8, 0#8, 0#8] {} 4 with
    | .stuck .invalidOpcode 1 final => decide (final.control = .stuck .invalidOpcode)
    | _ => false) = true := by
  native_decide

example :
    (
    match runSource "HALT" {} 0 with
    | .fuelExhausted 0 final => decide (final.control = .running)
    | _ => false) = true := by
  native_decide

example :
    (
    match runBytes [haltOpcode, 0#8, 0#8, 0#8]
        { data := [{ addr := 0#32, value := 0xff#8 }] } 4 with
    | .loadError (.loader (.codeDataOverlap 0#32)) => true
    | _ => false) = true := by
  native_decide

example :
    (
    match runBytes [haltOpcode, 0#8, 0#8, 0#8]
        { data := [{ addr := 0#32, value := 0xff#8 }], allowCodeDataOverlap := true } 4 with
    | .stuck .invalidOpcode 1 _ => true
    | _ => false) = true := by
  native_decide

end Runner
end Programmable
end TinyMemory
end Examples

end QfAbv
end LTS
end Ghot
