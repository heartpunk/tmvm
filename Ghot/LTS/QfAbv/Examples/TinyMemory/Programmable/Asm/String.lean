import Init.Data.String.Lemmas.Pattern.Split.Char

namespace Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm

/-- Split on one character, with a public list model for kernel proofs. -/
def splitOnChar (source : String) (separator : Char) : List String :=
  (source.split separator).toList.map String.Slice.copy

theorem splitOnChar_model (source : String) (separator : Char) :
    splitOnChar source separator =
      (source.toList.splitOn separator).map String.ofList := by
  simpa [splitOnChar] using
    (String.toList_split_char (s := source) (c := separator))

end Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm
