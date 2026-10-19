import Init.Data.String.Lemmas.IsEmpty
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Parser
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Spec.Line
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Correctness.Parser

/-!
Soundness of comment stripping, line normalization, and line parsing.
-/

namespace Ghot
namespace LTS
namespace QfAbv
namespace Examples
namespace TinyMemory
namespace Programmable
namespace Asm
namespace Correctness

theorem isLineCommentChar_iff {c : Char} :
    isLineCommentChar c = true <-> Spec.CommentMarker c := by
  simp [isLineCommentChar, Spec.CommentMarker, Bool.or_eq_true]

theorem stripCommentChars_sound (chars : List Char) :
    Spec.CommentStripDenotes chars (stripCommentChars chars) := by
  induction chars with
  | nil => exact .nil
  | cons c rest ih =>
      by_cases hmarker : isLineCommentChar c = true
      · simpa [stripCommentChars.eq_2, hmarker] using
          Spec.CommentStripDenotes.comment (isLineCommentChar_iff.mp hmarker)
      · have hnotMarker : Not (Spec.CommentMarker c) := by
          intro hc
          exact hmarker (isLineCommentChar_iff.mpr hc)
        simpa [stripCommentChars.eq_2, hmarker] using
          Spec.CommentStripDenotes.text hnotMarker ih

theorem normalizeLine_sound (source : String) :
    Spec.NormalizedLineDenotes source (normalizeLine source) := by
  refine Spec.NormalizedLineDenotes.intro (stripCommentChars_sound source.toList) ?_
  rfl

theorem parseLine_sound {source : String} {parsed : ParsedLine}
    (h : parseLine source = .ok parsed) :
    Spec.LineTextDenotes source parsed := by
  unfold parseLine at h
  simp only at h
  by_cases hempty : (normalizeLine source).isEmpty = true
  · have hresult : ({ label? := none, instr? := none } : ParsedLine) = parsed := by
      simpa [hempty] using h
    subst parsed
    exact Spec.LineTextDenotes.blank (normalizeLine_sound source)
      (String.isEmpty_iff.mp hempty)
  · rw [if_neg hempty] at h
    generalize hparts : splitOnChar (normalizeLine source) ':' = parts at h
    cases parts with
    | nil => simp at h
    | cons first tail =>
        cases tail with
        | nil =>
            cases hinstr : parseInstructionText first with
            | error err => simp [Bind.bind, Except.bind, hinstr] at h
            | ok instr =>
                have hresult :
                    ({ label? := none, instr? := some instr } : ParsedLine) = parsed := by
                  simpa [Bind.bind, Except.bind, hinstr] using h
                subst parsed
                exact Spec.LineTextDenotes.instruction (normalizeLine_sound source)
                  hparts (parseInstructionText_sound hinstr)
        | cons second extra =>
            cases extra with
            | cons third more => simp at h
            | nil =>
                simp only at h
                by_cases hlabel : validLabelName (trimAsciiString first) = true
                · rw [if_pos hlabel] at h
                  by_cases hrest : (trimAsciiString second).isEmpty = true
                  · rw [if_pos hrest] at h
                    have hresult :
                        ({ label? := some (trimAsciiString first), instr? := none } :
                          ParsedLine) = parsed := by
                      simpa using h
                    subst parsed
                    exact Spec.LineTextDenotes.labelOnly (normalizeLine_sound source)
                      hparts rfl (validLabelName_sound hlabel) rfl
                      (String.isEmpty_iff.mp hrest)
                  · rw [if_neg hrest] at h
                    cases hinstr : parseInstructionText (trimAsciiString second) with
                    | error err => simp [Bind.bind, Except.bind, hinstr] at h
                    | ok instr =>
                        have hresult :
                            ({ label? := some (trimAsciiString first),
                                instr? := some instr } : ParsedLine) = parsed := by
                          simpa [Bind.bind, Except.bind, hinstr] using h
                        subst parsed
                        exact Spec.LineTextDenotes.labeledInstruction
                          (normalizeLine_sound source) hparts rfl
                          (validLabelName_sound hlabel) rfl
                          (parseInstructionText_sound hinstr)
                · rw [if_neg hlabel] at h
                  simp at h

end Correctness
end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
