import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Audit
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.CLI
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Fixtures

/-!
Post-migration audit for programmable TinyMemory.

This module is intentionally small: importing it recompiles the programmable
core, encoding, assembler, loader, runner, CLI, and fixture checks after the old
fixed runner has been demoted. The examples below pin the trust-boundary facts
that should keep compiling as the active TinyMemory authority moves forward.
-/

namespace Ghot
namespace LTS
namespace QfAbv

open _root_.Ghot.QfAbv

namespace Examples
namespace TinyMemory
namespace Programmable
namespace Audit

/-- The programmable STS remains source-key well-formed. -/
example : C.WellFormed := C_wellFormed

/-- Terminal statuses remain terminal in the programmable STS. -/
example : C.transAt .halted = [] := halted_no_step
example (reason : StuckReason) : C.transAt (.stuck reason) = [] := stuck_no_step reason

/-- The executable enabled-edge view remains unique. -/
example {cfg : Config Status Γ} {t₁ t₂ : SymbolicTransition Status Γ}
    (h₁ : t₁ ∈ enabledTransitions cfg) (h₂ : t₂ ∈ enabledTransitions cfg) :
    t₁ = t₂ :=
  enabled_unique h₁ h₂

/-- The programmable STS remains deterministic at one step. -/
example {s s₁ s₂ : Config Status Γ} {t₁ t₂ : SymbolicTransition Status Γ}
    (h₁ : C.toLTS.Tr s t₁ s₁) (h₂ : C.toLTS.Tr s t₂ s₂) :
    s₁ = s₂ :=
  single_step_deterministic h₁ h₂

/-- The concrete runner still delegates next-state computation to the selected
STS transition's `nextConfig`. -/
example (cfg : Config Status Γ) (t : SymbolicTransition Status Γ) (next : Config Status Γ)
    (h : Runner.step cfg = .stepped t next) :
    next = t.nextConfig cfg :=
  Runner.step_stepped_nextConfig cfg t next h

/-- Runtime ambiguity remains unreachable in the programmable runner. -/
example (cfg : Config Status Γ) (enabled : List (SymbolicTransition Status Γ)) :
    Runner.step cfg ≠ .ambiguous enabled :=
  Runner.step_ambiguity_unreachable cfg enabled

/-- Primitive byte layout checks still compile. -/
example : (Encoding.encodePrimitive .halt).toList = [0#8, 0#8, 0#8, 0#8] := rfl
example : (Encoding.encodePrimitive (.addi 1#3 0#3 0xff#8)).toList =
    [addiOpcode, 1#8, 0#8, 0xff#8] := rfl
example : (Encoding.encodePrimitive (.add 3#3 1#3 2#3)).toList =
    [addOpcode, 3#8, 1#8, 2#8] := rfl
example : (Encoding.encodePrimitive (.lb 2#3 1#3 0x80#8)).toList =
    [lbOpcode, 2#8, 1#8, 0x80#8] := rfl
example : (Encoding.encodePrimitive (.sb 2#3 1#3 0xff#8)).toList =
    [sbOpcode, 2#8, 1#8, 0xff#8] := rfl
example : (Encoding.encodePrimitive (.beq 1#3 2#3 0xfc#8)).toList =
    [beqOpcode, 1#8, 2#8, 0xfc#8] := rfl

/-- Assembler labels and pseudoinstructions still use the current-pc branch
convention and one-instruction pseudo expansion. -/
example : Asm.resultEq (Asm.assembleProgram "JMP next\nnext: HALT")
    (.ok [beqOpcode, 0#8, 0#8, 4#8,
      haltOpcode, 0#8, 0#8, 0#8]) = true := by
  native_decide

example : Asm.resultEq (Asm.assembleProgram "LI x1, -1\nMOV x2, x1")
    (.ok [addiOpcode, 1#8, 0#8, 0xff#8,
      addiOpcode, 2#8, 1#8, 0#8]) = true := by
  native_decide

/-- Loader and runner checks still compile after old fixed authority demotion. -/
example : Loader.loadBytesErrorEq
    (Loader.loadBytes [haltOpcode, 0#8, 0#8, 0#8]
      { data := [{ addr := 0#32, value := 0xff#8 }] })
    (.error (.codeDataOverlap 0#32)) = true := by
  native_decide

example :
    (
    match Runner.runSource "ADDI x1, x0, 1\nHALT" {} 4 with
    | .halted 2 final => decide (readReg (Runner.configRegs final) 1#3 = 1#32)
    | _ => false) = true := by
  native_decide

/-- The old fixed behavior survives as programmable fixture coverage. -/
example : Fixtures.fixtures.map (fun f => (f.name, Fixtures.fixturePasses f)) =
    [ ("zero-load", true)
    , ("nonzero-load-store", true)
    , ("wraparound-store", true)
    , ("address-variation", true)
    , ("load-overwrites-initial", true)
    , ("start-halt", true)
    , ("start-branch-zero", true)
    , ("start-branch-nonzero", true)
    ] := by
  native_decide

end Audit
end Programmable
end TinyMemory
end Examples

end QfAbv
end LTS
end Ghot
