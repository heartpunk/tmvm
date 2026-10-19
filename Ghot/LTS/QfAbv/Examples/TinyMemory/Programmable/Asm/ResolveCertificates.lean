import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Resolve

namespace Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Certificate

/-- Resolve two instruction lists independently, then append their results. -/
theorem resolveInstructions_append (labels) (left right) :
    resolveInstructions labels (left ++ right) = (do
      let leftResolved ← resolveInstructions labels left
      let rightResolved ← resolveInstructions labels right
      pure (leftResolved ++ rightResolved)) := by
  induction left with
  | nil =>
      simp only [List.nil_append, resolveInstructions]
      cases resolveInstructions labels right <;> rfl
  | cons head tail ih =>
      rcases head with ⟨pc, instr⟩
      simp only [List.cons_append, resolveInstructions]
      cases hparsed : parsedToPrimitive labels pc instr with
      | error error =>
          rfl
      | ok primitive =>
          rw [ih]
          cases resolveInstructions labels tail <;>
            cases resolveInstructions labels right <;> rfl

theorem resolveInstructions_append_ok
    (hleft : resolveInstructions labels left = .ok leftResolved)
    (hright : resolveInstructions labels right = .ok rightResolved) :
    resolveInstructions labels (left ++ right) =
      .ok (leftResolved ++ rightResolved) := by
  rw [resolveInstructions_append, hleft, hright]
  rfl

end Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Certificate
