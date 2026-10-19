import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.RelocatableCertificates

/-!
Small kernel fixtures for the relocatable certificate interface.  The positive
fixture exercises composition through the real collector; the negative fixture
proves both the named merge duplicate and the real collector error.
-/

namespace Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Relocatable.Tests

open Certificate

private def alphaParsed : ParsedLine :=
  { label? := some "alpha", instr? := none }

private theorem alphaParse : parseLine "alpha:" = .ok alphaParsed := by
  apply Certificate.parseLine_label_only "alpha:" "alpha:" "alpha" "" "alpha"
  · unfold normalizeLine
    rw [Certificate.trimAsciiString_eq_model]
    rfl
  · decide
  · exact Certificate.splitOnChar_eq_of_eq_intercalate
      _ _ _ rfl (by decide) (by simp)
  · rw [Certificate.trimAsciiString_eq_model]
    rfl
  · decide
  · rw [Certificate.trimAsciiString_eq_model]
    rfl

private def zetaParsed : ParsedLine :=
  { label? := some "zeta", instr? := none }

private theorem zetaParse : parseLine "zeta:" = .ok zetaParsed := by
  apply Certificate.parseLine_label_only "zeta:" "zeta:" "zeta" "" "zeta"
  · unfold normalizeLine
    rw [Certificate.trimAsciiString_eq_model]
    rfl
  · decide
  · exact Certificate.splitOnChar_eq_of_eq_intercalate
      _ _ _ rfl (by decide) (by simp)
  · rw [Certificate.trimAsciiString_eq_model]
    rfl
  · decide
  · rw [Certificate.trimAsciiString_eq_model]
    rfl

private def alphaSummary : RelocatableSummary where
  lines := ["alpha:"]
  parsed := [alphaParsed]
  lineCount := 1
  byteCount := 0
  labels := [("alpha", 0)]
  located := []
  sortedNames := ["alpha"]

private theorem alphaValid : Valid alphaSummary := by
  refine {
    parses := .cons alphaParse .nil
    scans := LocalScan.labelOnly (by simp [Spec.LabelAbsent]) LocalScan.nil
    lineCount_eq_lines := rfl
    lineCount_eq_parsed := rfl
    byteCount_eq_located := rfl
    inventorySorted := by simp [StrictlySorted, alphaSummary]
    inventoryExact := by simp [ExactInventory, alphaSummary, labelNames]
  }

private def zetaSummary : RelocatableSummary where
  lines := ["zeta:"]
  parsed := [zetaParsed]
  lineCount := 1
  byteCount := 0
  labels := [("zeta", 0)]
  located := []
  sortedNames := ["zeta"]

private theorem zetaValid : Valid zetaSummary := by
  refine {
    parses := .cons zetaParse .nil
    scans := LocalScan.labelOnly (by simp [Spec.LabelAbsent]) LocalScan.nil
    lineCount_eq_lines := rfl
    lineCount_eq_parsed := rfl
    byteCount_eq_located := rfl
    inventorySorted := by simp [StrictlySorted, zetaSummary]
    inventoryExact := by simp [ExactInventory, zetaSummary, labelNames]
  }

theorem positive_merge :
    mergeInventories alphaSummary.sortedNames zetaSummary.sortedNames =
      .ok ["alpha", "zeta"] := by
  simp [alphaSummary, zetaSummary, mergeInventories]

theorem positive_composition_valid :
    Valid (alphaSummary.combineWithInventory zetaSummary ["alpha", "zeta"]) :=
  alphaValid.combineWithInventory zetaValid positive_merge

theorem positive_real_collector :
    collectLines (alphaSummary.lines ++ zetaSummary.lines) 0 0 [] [] =
      .ok ([("alpha", 0), ("zeta", 0)], []) := by
  simpa only [collectLines.eq_1, alphaSummary, zetaSummary,
    RelocatableSummary.combineWithInventory, List.append_nil, List.nil_append,
    List.cons_append, relocateLabels_zero, relocateLocated_zero] using
    positive_composition_valid.collect [] 0 0 [] [] (by
      simp [NamesDisjoint, labelNames])

private def duplicateParsed : ParsedLine :=
  { label? := some "duplicate", instr? := none }

private theorem duplicateParse :
    parseLine "duplicate:" = .ok duplicateParsed := by
  apply Certificate.parseLine_label_only
    "duplicate:" "duplicate:" "duplicate" "" "duplicate"
  · unfold normalizeLine
    rw [Certificate.trimAsciiString_eq_model]
    rfl
  · decide
  · exact Certificate.splitOnChar_eq_of_eq_intercalate
      _ _ _ rfl (by decide) (by simp)
  · rw [Certificate.trimAsciiString_eq_model]
    rfl
  · decide
  · rw [Certificate.trimAsciiString_eq_model]
    rfl

private def duplicateLeft : RelocatableSummary where
  lines := ["duplicate:"]
  parsed := [duplicateParsed]
  lineCount := 1
  byteCount := 0
  labels := [("duplicate", 0)]
  located := []
  sortedNames := ["duplicate"]

private def duplicateRight : RelocatableSummary := duplicateLeft

private theorem duplicateLeftValid : Valid duplicateLeft := by
  refine {
    parses := .cons duplicateParse .nil
    scans := LocalScan.labelOnly (by simp [Spec.LabelAbsent]) LocalScan.nil
    lineCount_eq_lines := rfl
    lineCount_eq_parsed := rfl
    byteCount_eq_located := rfl
    inventorySorted := by simp [StrictlySorted, duplicateLeft]
    inventoryExact := by simp [ExactInventory, duplicateLeft, labelNames]
  }

private theorem duplicateRightValid : Valid duplicateRight := by
  simpa [duplicateRight] using duplicateLeftValid

theorem duplicate_merge_named :
    mergeInventories duplicateLeft.sortedNames duplicateRight.sortedNames =
      .duplicate "duplicate" := by
  simp [duplicateLeft, duplicateRight, mergeInventories]

theorem duplicate_cross_disjoint_impossible :
    ¬ CrossDisjoint duplicateLeft duplicateRight :=
  mergeInventories_duplicate_not_disjoint duplicate_merge_named

theorem duplicate_real_collector :
    collectLines (duplicateLeft.lines ++ duplicateRight.lines) 0 0 [] [] =
      .error (.duplicateLabel "duplicate") := by
  simp [duplicateLeft, duplicateRight, duplicateParsed, collectLines,
    duplicateParse,
    labelExists, Bind.bind, Except.bind]

end Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Relocatable.Tests
