import Init.Data.List.Pairwise
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Program
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Spec.Program
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Correctness.Collect
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Correctness.Lowering

/-!
Whole-program refinement and exact assembled byte-image witnesses.
-/

namespace Ghot
namespace LTS
namespace QfAbv
namespace Examples
namespace TinyMemory
namespace Programmable
namespace Asm
namespace Correctness

open Encoding

theorem collectLinesDenotes_decompose
    {lines : List String} {sourceLine pc : Nat}
    {labels outLabels : List (String × Nat)}
    {located outLocated : List (Nat × ParsedInstruction)}
    (h : Spec.CollectLinesDenotes lines sourceLine pc labels located
      outLabels outLocated) :
    exists semanticLines,
      Spec.ListDenotes Spec.LineTextDenotes lines semanticLines /\
      Spec.SourceOccurrences semanticLines sourceLine pc labels located
        outLabels outLocated := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | blank lineDenotes tail ih =>
      rcases ih with ⟨semanticLines, hlines, hoccurrence⟩
      exact ⟨{ label? := none, instr? := none } :: semanticLines,
        .cons lineDenotes hlines, .blank hoccurrence⟩
  | instruction lineDenotes tail ih =>
      rcases ih with ⟨semanticLines, hlines, hoccurrence⟩
      exact ⟨{ label? := none, instr? := some _ } :: semanticLines,
        .cons lineDenotes hlines, .instruction hoccurrence⟩
  | labelOnly lineDenotes absent tail ih =>
      rcases ih with ⟨semanticLines, hlines, hoccurrence⟩
      exact ⟨{ label? := some _, instr? := none } :: semanticLines,
        .cons lineDenotes hlines, .labelOnly absent hoccurrence⟩
  | labeledInstruction lineDenotes absent tail ih =>
      rcases ih with ⟨semanticLines, hlines, hoccurrence⟩
      exact ⟨{ label? := some _, instr? := some _ } :: semanticLines,
        .cons lineDenotes hlines, .labeledInstruction absent hoccurrence⟩

theorem labelsUnique_append {labels : List (String × Nat)} {label : String}
    {pc : Nat} (hunique : labels.Pairwise (fun a b => a.1 ≠ b.1))
    (habsent : Spec.LabelAbsent label labels) :
    (labels ++ [(label, pc)]).Pairwise (fun a b => a.1 ≠ b.1) := by
  rw [List.pairwise_append]
  refine ⟨hunique, by simp, ?_⟩
  intro entry hentry appended happended
  simp only [List.mem_singleton] at happended
  subst appended
  exact habsent entry.1 entry.2 hentry

theorem sourceOccurrences_labelsUnique
    {semanticLines : List ParsedLine} {sourceLine pc : Nat}
    {labels outLabels : List (String × Nat)}
    {located outLocated : List (Nat × ParsedInstruction)}
    (h : Spec.SourceOccurrences semanticLines sourceLine pc labels located
      outLabels outLocated)
    (hunique : labels.Pairwise (fun a b => a.1 ≠ b.1)) :
    outLabels.Pairwise (fun a b => a.1 ≠ b.1) := by
  induction h with
  | nil => exact hunique
  | blank tail ih => exact ih hunique
  | instruction tail ih => exact ih hunique
  | labelOnly absent tail ih => exact ih (labelsUnique_append hunique absent)
  | labeledInstruction absent tail ih =>
      exact ih (labelsUnique_append hunique absent)

def LocatedAligned (located : List (Nat × ParsedInstruction)) : Prop :=
  forall pc instr, (pc, instr) ∈ located -> pc % instructionBytes = 0

theorem locatedAligned_append {located : List (Nat × ParsedInstruction)}
    {pc : Nat} {instr : ParsedInstruction}
    (hlocated : LocatedAligned located) (hpc : pc % instructionBytes = 0) :
    LocatedAligned (located ++ [(pc, instr)]) := by
  intro candidate candidateInstr hmem
  simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with hmem | htail
  · exact hlocated candidate candidateInstr hmem
  · rcases htail with ⟨rfl, rfl⟩
    exact hpc

theorem sourceOccurrences_aligned
    {semanticLines : List ParsedLine} {sourceLine pc : Nat}
    {labels outLabels : List (String × Nat)}
    {located outLocated : List (Nat × ParsedInstruction)}
    (h : Spec.SourceOccurrences semanticLines sourceLine pc labels located
      outLabels outLocated)
    (hpc : pc % instructionBytes = 0)
    (hlocated : LocatedAligned located) :
    LocatedAligned outLocated := by
  induction h with
  | nil => exact hlocated
  | blank tail ih => exact ih hpc hlocated
  | instruction tail ih =>
      apply ih
      · simp [hpc]
      · exact locatedAligned_append hlocated hpc
  | labelOnly absent tail ih => exact ih hpc hlocated
  | labeledInstruction absent tail ih =>
      apply ih
      · simp [hpc]
      · exact locatedAligned_append hlocated hpc

theorem sourceOccurrencesAtZero_aligned
    {semanticLines : List ParsedLine}
    {labels : List (String × Nat)}
    {located : List (Nat × ParsedInstruction)}
    (h : Spec.SourceOccurrencesAtZero semanticLines labels located) :
    LocatedAligned located := by
  exact sourceOccurrences_aligned h (by decide) (by simp [LocatedAligned])

theorem parseProgram_sound {source : String}
    {program : List PrimitiveInstruction}
    (h : parseProgram source = .ok program) :
    Spec.SourceProgramDenotes source program := by
  unfold parseProgram at h
  cases hcollect : collectLines (splitOnChar source '\n') 1 0 [] [] with
  | error err => simp [Bind.bind, Except.bind, hcollect] at h
  | ok collected =>
      rcases collected with ⟨labels, located⟩
      cases hresolve : resolveInstructions labels located with
      | error err =>
          simp [Bind.bind, Except.bind, hcollect, hresolve] at h
      | ok resolved =>
          have hprogram : resolved = program := by
            simpa [Bind.bind, Except.bind, hcollect, hresolve] using h
          subst program
          have hcollection := collectLines_sound hcollect
          rcases collectLinesDenotes_decompose hcollection with
            ⟨semanticLines, hlines, hoccurrence⟩
          have hlowering := resolveInstructions_sound hresolve
          obtain ⟨numberedLines, hnumbered⟩ :=
            Spec.sourceLinesEnumerated_exists semanticLines 1
          exact Spec.SourceProgramDenotes.intro rfl hlines
            (sourceOccurrences_labelsUnique hoccurrence (by simp))
            hoccurrence hnumbered hlowering
            (locatedProgramLowers_length hlowering)

inductive AssemblyWitness (source : String) (bytes : List Byte) : Prop where
  | intro {program : List PrimitiveInstruction}
      (sourceDenotes : Spec.SourceProgramDenotes source program)
      (parsed : parseProgram source = .ok program)
      (image : Encoding.Program.Image program bytes) :
      AssemblyWitness source bytes

theorem assembleProgram_sound {source : String} {bytes : List Byte}
    (h : assembleProgram source = .ok bytes) :
    AssemblyWitness source bytes := by
  unfold assembleProgram at h
  cases hprogram : parseProgram source with
  | error err => simp [Bind.bind, Except.bind, hprogram] at h
  | ok program =>
      have hbytes : encodeProgram program = bytes := by
        simpa [Bind.bind, Except.bind, hprogram] using h
      subst bytes
      exact AssemblyWitness.intro (parseProgram_sound hprogram) hprogram (by
        simpa [encodeProgram] using Encoding.Program.image_encode program)

theorem parsePrimitiveProgram_sound {source : String}
    {program : List PrimitiveInstruction}
    (h : parsePrimitiveProgram source = .ok program) :
    Spec.SourceProgramDenotes source program := by
  exact parseProgram_sound (by simpa [parsePrimitiveProgram] using h)

theorem assemblePrimitiveProgram_sound {source : String} {bytes : List Byte}
    (h : assemblePrimitiveProgram source = .ok bytes) :
    AssemblyWitness source bytes := by
  exact assembleProgram_sound (by simpa [assemblePrimitiveProgram] using h)

end Correctness
end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
