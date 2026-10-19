import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Resolve
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Spec.Collect
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Correctness.Line

/-!
Soundness of duplicate-label checking and line collection.
-/

namespace Ghot
namespace LTS
namespace QfAbv
namespace Examples
namespace TinyMemory
namespace Programmable
namespace Asm
namespace Correctness

theorem labelExists_false_sound {name : String} {labels : List (String × Nat)}
    (h : labelExists name labels = false) :
    Spec.LabelAbsent name labels := by
  induction labels with
  | nil =>
      intro candidate addr hmem
      simp at hmem
  | cons entry rest ih =>
      rcases entry with ⟨candidate, addr⟩
      by_cases heq : candidate = name
      · simp [labelExists, heq] at h
      · have hrest : labelExists name rest = false := by
          simpa [labelExists, heq] using h
        intro candidate' addr' hmem
        simp only [List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with hhead | htail
        · rcases hhead with ⟨rfl, rfl⟩
          exact heq
        · exact ih hrest candidate' addr' htail

theorem collectLines_sound {lines : List String} {sourceLine pc : Nat}
    {labels outLabels : List (String × Nat)}
    {instrs outInstrs : List (Nat × ParsedInstruction)}
    (h : collectLines lines sourceLine pc labels instrs =
      .ok (outLabels, outInstrs)) :
    Spec.CollectLinesDenotes lines sourceLine pc labels instrs
      outLabels outInstrs := by
  induction lines generalizing sourceLine pc labels instrs with
  | nil =>
      have hresult : (labels, instrs) = (outLabels, outInstrs) := by
        simpa [collectLines] using h
      cases hresult
      exact .nil
  | cons line rest ih =>
      rw [collectLines.eq_2] at h
      cases hparsed : parseLine line with
      | error err => simp [Bind.bind, Except.bind, hparsed] at h
      | ok parsed =>
          rcases parsed with ⟨label?, instr?⟩
          cases label? with
          | none =>
              cases instr? with
              | none =>
                  have htail :
                      collectLines rest (sourceLine + 1) pc labels instrs =
                        .ok (outLabels, outInstrs) := by
                    simpa [Bind.bind, Except.bind, hparsed] using h
                  exact Spec.CollectLinesDenotes.blank (parseLine_sound hparsed)
                    (ih htail)
              | some instr =>
                  have htail :
                      collectLines rest (sourceLine + 1) (pc + instructionBytes)
                        labels (instrs ++ [(pc, instr)]) =
                          .ok (outLabels, outInstrs) := by
                    simpa [Bind.bind, Except.bind, hparsed] using h
                  exact Spec.CollectLinesDenotes.instruction (parseLine_sound hparsed)
                    (ih htail)
          | some label =>
              by_cases hexists : labelExists label labels = true
              · simp [Bind.bind, Except.bind, hparsed, hexists] at h
              · have habsent : Spec.LabelAbsent label labels := by
                  apply labelExists_false_sound
                  simpa using hexists
                cases instr? with
                | none =>
                    have htail :
                        collectLines rest (sourceLine + 1) pc
                          (labels ++ [(label, pc)]) instrs =
                            .ok (outLabels, outInstrs) := by
                      simpa [Bind.bind, Except.bind, hparsed, hexists] using h
                    exact Spec.CollectLinesDenotes.labelOnly (parseLine_sound hparsed)
                      habsent (ih htail)
                | some instr =>
                    have htail :
                        collectLines rest (sourceLine + 1) (pc + instructionBytes)
                          (labels ++ [(label, pc)]) (instrs ++ [(pc, instr)]) =
                            .ok (outLabels, outInstrs) := by
                      simpa [Bind.bind, Except.bind, hparsed, hexists] using h
                    exact Spec.CollectLinesDenotes.labeledInstruction
                      (parseLine_sound hparsed) habsent (ih htail)

end Correctness
end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
