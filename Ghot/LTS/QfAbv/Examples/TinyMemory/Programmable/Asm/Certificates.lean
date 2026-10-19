import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Resolve
import Init.Data.String.Lemmas.Pattern.Split.Char
import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred
import Init.Data.String.Lemmas.TakeDrop
import Init.Data.List.TakeDrop

namespace Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Certificate

private theorem List.dropWhile_eq_self_of_head_any_eq_false
    {p : α -> Bool} {xs : List α}
    (h : xs.head?.any p = false) :
    xs.dropWhile p = xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
      change p x = false at h
      simp [h]

private theorem slice_toList_copy_dropWhile
    (s : String.Slice) (p : Char -> Bool) :
    (s.dropWhile p).copy.toList = s.copy.toList.dropWhile p := by
  have hsplit :
      (s.takeWhile p).copy.toList ++ (s.dropWhile p).copy.toList =
        s.copy.toList := by
    have h := congrArg String.toList
      (String.Slice.takeWhile_append_dropWhile (s := s) (pat := p))
    rw [String.toList_append] at h
    exact h
  have hall : forall c, c ∈ (s.takeWhile p).copy.toList -> p c := by
    have h : (s.takeWhile p).copy.toList.all p = true := by
      rw [← String.Slice.all_bool_eq]
      exact String.Slice.all_takeWhile
    exact List.all_eq_true.mp h
  have hstop : (s.dropWhile p).copy.toList.head?.any p = false := by
    rw [← String.Slice.startsWith_bool_eq_head?]
    exact String.Slice.startsWith_dropWhile
  symm
  rw [← hsplit, List.dropWhile_append_of_pos hall,
    List.dropWhile_eq_self_of_head_any_eq_false hstop]

private theorem slice_toList_copy_dropEndWhile
    (s : String.Slice) (p : Char -> Bool) :
    (s.dropEndWhile p).copy.toList =
      (s.copy.toList.reverse.dropWhile p).reverse := by
  have hsplit :
      (s.dropEndWhile p).copy.toList ++ (s.takeEndWhile p).copy.toList =
        s.copy.toList := by
    have h := congrArg String.toList
      (String.Slice.dropEndWhile_append_takeEndWhile (s := s) (pat := p))
    rw [String.toList_append] at h
    exact h
  have hall : forall c, c ∈ (s.takeEndWhile p).copy.toList -> p c := by
    have h : (s.takeEndWhile p).copy.toList.all p = true := by
      rw [← String.Slice.revAll_bool_eq]
      exact String.Slice.revAll_takeEndWhile
    exact List.all_eq_true.mp h
  have hallRev :
      forall c, c ∈ (s.takeEndWhile p).copy.toList.reverse -> p c := by
    intro c hc
    apply hall c
    simpa using hc
  have hstop : (s.dropEndWhile p).copy.toList.getLast?.any p = false := by
    rw [← String.Slice.endsWith_bool_eq_getLast?]
    exact String.Slice.endsWith_dropEndWhile
  have hstopRev :
      (s.dropEndWhile p).copy.toList.reverse.head?.any p = false := by
    simpa using hstop
  have hsplitRev :
      s.copy.toList.reverse =
        (s.takeEndWhile p).copy.toList.reverse ++
          (s.dropEndWhile p).copy.toList.reverse := by
    rw [← hsplit]
    simp
  have hdrop :
      s.copy.toList.reverse.dropWhile p =
        (s.dropEndWhile p).copy.toList.reverse := by
    rw [hsplitRev, List.dropWhile_append_of_pos hallRev,
      List.dropWhile_eq_self_of_head_any_eq_false hstopRev]
  rw [hdrop, List.reverse_reverse]

/-- Lean's slice trim and the assembler lexer recognize the same whitespace. -/
theorem isWhitespace_eq_isAsciiWhitespace (c : Char) :
    Char.isWhitespace c = isAsciiWhitespace c := by
  unfold Char.isWhitespace isAsciiWhitespace
  have htab : decide (c = '\t') = decide (c.toNat = 9) := by
    congr 1
    apply propext
    rw [← Char.toNat_inj]
    rfl
  have hnewline : decide (c = '\n') = decide (c.toNat = 10) := by
    congr 1
    apply propext
    rw [← Char.toNat_inj]
    rfl
  have hreturn : decide (c = '\r') = decide (c.toNat = 13) := by
    congr 1
    apply propext
    rw [← Char.toNat_inj]
    rfl
  rw [htab, hnewline, hreturn]
  ac_rfl

/-- Transparent proof model of the assembler's public slice-based trim. -/
def trimAsciiStringModel (s : String) : String :=
  String.ofList <|
    ((s.toList.dropWhile isAsciiWhitespace).reverse.dropWhile
      isAsciiWhitespace).reverse

/-- The proof model preserves the public trim operation on every string. -/
theorem trimAsciiString_eq_model (s : String) :
    trimAsciiString s = trimAsciiStringModel s := by
  unfold trimAsciiString trimAsciiStringModel
  rw [← String.toList_inj]
  simp only [String.toList_ofList]
  unfold String.Slice.toString
  unfold String.trimAscii String.Slice.trimAscii String.Slice.trimAsciiStart
    String.Slice.trimAsciiEnd
  rw [slice_toList_copy_dropEndWhile, slice_toList_copy_dropWhile]
  have hpredicate : Char.isWhitespace = isAsciiWhitespace := by
    funext c
    exact isWhitespace_eq_isAsciiWhitespace c
  rw [hpredicate]
  simp

/-- Split an explicitly intercalated nonempty clean line manifest exactly. -/
theorem splitOnChar_eq_of_eq_intercalate
    (source : String) (separator : Char) (lines : List String)
    (hsource :
      source = String.intercalate (String.singleton separator) lines)
    (hne : lines ≠ [])
    (hclean : forall line, line ∈ lines -> separator ∉ line.toList) :
    splitOnChar source separator = lines := by
  subst source
  rw [splitOnChar_model, ← String.toList_split_char]
  simpa [hne] using
    (String.toList_split_intercalate (c := separator) (l := lines) hclean)

theorem parseLine_blank_of_normalize
    (source : String)
    (hnormalized : normalizeLine source = "") :
    parseLine source = .ok { label? := none, instr? := none } := by
  simp [parseLine, hnormalized]

theorem parseLine_comment_of_strip
    (source : String)
    (hstrip : stripComment source = "") :
    parseLine source = .ok { label? := none, instr? := none } := by
  apply parseLine_blank_of_normalize
  have hempty : trimAsciiString "" = "" := by
    rw [trimAsciiString_eq_model]
    rfl
  simp [normalizeLine, hstrip, hempty]

theorem parseLine_label_only
    (source normalized labelText restText label : String)
    (hnormalized : normalizeLine source = normalized)
    (hnonempty : normalized.isEmpty = false)
    (hparts : splitOnChar normalized ':' = [labelText, restText])
    (hlabel : trimAsciiString labelText = label)
    (hvalid : validLabelName label = true)
    (hrest : trimAsciiString restText = "") :
    parseLine source = .ok { label? := some label, instr? := none } := by
  simp [parseLine, hnormalized, hnonempty, hparts, hlabel, hvalid, hrest]

theorem parseLine_instruction
    (source normalized text : String) (instr : ParsedInstruction)
    (hnormalized : normalizeLine source = normalized)
    (hnonempty : normalized.isEmpty = false)
    (hparts : splitOnChar normalized ':' = [text])
    (hinstr : parseInstructionText text = .ok instr) :
    parseLine source = .ok { label? := none, instr? := some instr } := by
  simp [parseLine, hnormalized, hnonempty, hparts, hinstr,
    Bind.bind, Except.bind]

/-- Kernel certificate that corresponding source lines parse to expected data. -/
inductive LinesParse : List String -> List ParsedLine -> Prop where
  | nil : LinesParse [] []
  | cons (head : parseLine line = .ok parsed)
      (tail : LinesParse lines parseds) :
      LinesParse (line :: lines) (parsed :: parseds)

/-- Continue the real collector after parsing a certified prefix once. -/
def collectParsedLinesThen :
    List ParsedLine -> List String -> Nat -> Nat ->
      List (String × Nat) -> List (Nat × ParsedInstruction) ->
      Except AsmError
        (List (String × Nat) × List (Nat × ParsedInstruction))
  | [], rest, sourceLine, pc, labels, instrs =>
      collectLines rest sourceLine pc labels instrs
  | parsed :: parseds, rest, sourceLine, pc, labels, instrs => do
      let labels' <-
        match parsed.label? with
        | none => .ok labels
        | some label =>
            if labelExists label labels then
              .error (.duplicateLabel label)
            else
              .ok (labels ++ [(label, pc)])
      match parsed.instr? with
      | none =>
          collectParsedLinesThen parseds rest
            (sourceLine + 1) pc labels' instrs
      | some instr =>
          collectParsedLinesThen parseds rest
            (sourceLine + 1) (pc + instructionBytes)
            labels' (instrs ++ [(pc, instr)])

/-- Parsing certificates rewrite a real collector prefix to the proof helper. -/
theorem collectLines_append_eq_collectParsedLinesThen
    (hparse : LinesParse lines parseds) :
    collectLines (lines ++ rest) sourceLine pc labels instrs =
      collectParsedLinesThen
        parseds rest sourceLine pc labels instrs := by
  induction hparse generalizing sourceLine pc labels instrs with
  | nil => rfl
  | @cons line parsed lines parseds hhead htail ih =>
      rw [List.cons_append, collectLines.eq_2, hhead]
      rcases parsed with ⟨label?, instr?⟩
      cases label? with
      | none =>
          cases instr? <;>
            simp [collectParsedLinesThen, ih, Bind.bind, Except.bind]
      | some label =>
          cases hexists : labelExists label labels <;>
            cases instr? <;>
              simp [collectParsedLinesThen, hexists, ih, Bind.bind, Except.bind]

end Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Certificate
