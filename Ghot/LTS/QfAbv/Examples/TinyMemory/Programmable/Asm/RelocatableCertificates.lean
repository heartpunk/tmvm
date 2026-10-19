import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Certificates
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Correctness.Collect
import Init.Data.List.Sort.Lemmas

/-!
Relocatable exact-source certificates for independently compiled assembler
source ranges.

This module is fixture-independent.  It connects an exact `LinesParse`
certificate and a local zero-based scan to the real `collectLines` semantics.
-/

namespace Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Relocatable

open Certificate

def labelNames (labels : List (String × Nat)) : List String :=
  labels.map fun entry => entry.1

def NamesDisjoint (left right : List String) : Prop :=
  ∀ name, name ∈ left → name ∈ right → False

def relocateLabels (base : Nat) (labels : List (String × Nat)) :
    List (String × Nat) :=
  labels.map fun entry => (entry.1, base + entry.2)

def relocateLocated (base : Nat)
    (located : List (Nat × ParsedInstruction)) :
    List (Nat × ParsedInstruction) :=
  located.map fun entry => (base + entry.1, entry.2)

@[simp] theorem labelNames_nil : labelNames [] = [] := rfl

@[simp] theorem labelNames_append (left right : List (String × Nat)) :
    labelNames (left ++ right) = labelNames left ++ labelNames right := by
  simp [labelNames]

@[simp] theorem labelNames_relocateLabels (base : Nat)
    (labels : List (String × Nat)) :
    labelNames (relocateLabels base labels) = labelNames labels := by
  simp [labelNames, relocateLabels]

@[simp] theorem relocateLabels_nil (base : Nat) :
    relocateLabels base [] = [] := rfl

@[simp] theorem relocateLocated_nil (base : Nat) :
    relocateLocated base [] = [] := rfl

@[simp] theorem relocateLabels_zero (labels : List (String × Nat)) :
    relocateLabels 0 labels = labels := by
  simp [relocateLabels]

@[simp] theorem relocateLocated_zero
    (located : List (Nat × ParsedInstruction)) :
    relocateLocated 0 located = located := by
  simp [relocateLocated]

@[simp] theorem relocateLabels_append (base : Nat)
    (left right : List (String × Nat)) :
    relocateLabels base (left ++ right) =
      relocateLabels base left ++ relocateLabels base right := by
  simp [relocateLabels]

@[simp] theorem relocateLocated_append (base : Nat)
    (left right : List (Nat × ParsedInstruction)) :
    relocateLocated base (left ++ right) =
      relocateLocated base left ++ relocateLocated base right := by
  simp [relocateLocated]

@[simp] theorem relocateLabels_add (first second : Nat)
    (labels : List (String × Nat)) :
    relocateLabels first (relocateLabels second labels) =
      relocateLabels (first + second) labels := by
  simp [relocateLabels, Nat.add_assoc]

@[simp] theorem relocateLocated_add (first second : Nat)
    (located : List (Nat × ParsedInstruction)) :
    relocateLocated first (relocateLocated second located) =
      relocateLocated (first + second) located := by
  simp [relocateLocated, Nat.add_assoc]

theorem labelExists_eq_false_iff {name : String}
    {labels : List (String × Nat)} :
    labelExists name labels = false ↔ name ∉ labelNames labels := by
  induction labels with
  | nil => simp [labelExists, labelNames]
  | cons entry rest ih =>
      rcases entry with ⟨candidate, address⟩
      by_cases hname : candidate = name
      · simp [labelExists, labelNames, hname]
      · have hname' : name ≠ candidate := Ne.symm hname
        simp [labelExists, labelNames, hname, hname', ih]

@[simp] theorem mem_labelNames {name : String}
    {labels : List (String × Nat)} :
    name ∈ labelNames labels ↔ ∃ address, (name, address) ∈ labels := by
  simp [labelNames]

theorem labelAbsent_iff_not_mem_labelNames {name : String}
    {labels : List (String × Nat)} :
    Spec.LabelAbsent name labels ↔ name ∉ labelNames labels := by
  constructor
  · intro absent hmem
    rcases mem_labelNames.mp hmem with ⟨address, hpair⟩
    exact (absent name address hpair) rfl
  · intro hnot candidate address hpair heq
    subst candidate
    apply hnot
    exact mem_labelNames.mpr ⟨address, hpair⟩

theorem labelNames_append_label_nodup {labels : List (String × Nat)}
    {label : String} {pc : Nat} (initial : (labelNames labels).Nodup)
    (absent : Spec.LabelAbsent label labels) :
    (labelNames (labels ++ [(label, pc)])).Nodup := by
  rw [labelNames_append, List.nodup_append]
  refine ⟨initial, by simp [labelNames], ?_⟩
  intro candidate hcandidate appended happended
  simp [labelNames] at happended
  subst appended
  intro heq
  subst candidate
  exact (labelAbsent_iff_not_mem_labelNames.mp absent) hcandidate

/-- A local scan mirrors the real collector after parsing, but records all PCs
relative to the beginning of the range. -/
inductive LocalScan :
    List ParsedLine → Nat → Nat → List (String × Nat) →
      List (Nat × ParsedInstruction) → Nat → Nat →
        List (String × Nat) → List (Nat × ParsedInstruction) → Prop where
  | nil {sourceLine pc : Nat} {labels : List (String × Nat)}
      {located : List (Nat × ParsedInstruction)} :
      LocalScan [] sourceLine pc labels located sourceLine pc labels located
  | blank {rest : List ParsedLine} {sourceLine pc outSourceLine outPc : Nat}
      {labels outLabels : List (String × Nat)}
      {located outLocated : List (Nat × ParsedInstruction)}
      (tail : LocalScan rest (sourceLine + 1) pc labels located
        outSourceLine outPc outLabels outLocated) :
      LocalScan ({ label? := none, instr? := none } :: rest)
        sourceLine pc labels located outSourceLine outPc outLabels outLocated
  | instruction {rest : List ParsedLine}
      {sourceLine pc outSourceLine outPc : Nat}
      {labels outLabels : List (String × Nat)}
      {located outLocated : List (Nat × ParsedInstruction)}
      {instr : ParsedInstruction}
      (tail : LocalScan rest (sourceLine + 1) (pc + instructionBytes)
        labels (located ++ [(pc, instr)])
        outSourceLine outPc outLabels outLocated) :
      LocalScan ({ label? := none, instr? := some instr } :: rest)
        sourceLine pc labels located outSourceLine outPc outLabels outLocated
  | labelOnly {rest : List ParsedLine}
      {sourceLine pc outSourceLine outPc : Nat}
      {labels outLabels : List (String × Nat)}
      {located outLocated : List (Nat × ParsedInstruction)} {label : String}
      (absent : Spec.LabelAbsent label labels)
      (tail : LocalScan rest (sourceLine + 1) pc
        (labels ++ [(label, pc)]) located
        outSourceLine outPc outLabels outLocated) :
      LocalScan ({ label? := some label, instr? := none } :: rest)
        sourceLine pc labels located outSourceLine outPc outLabels outLocated
  | labeledInstruction {rest : List ParsedLine}
      {sourceLine pc outSourceLine outPc : Nat}
      {labels outLabels : List (String × Nat)}
      {located outLocated : List (Nat × ParsedInstruction)}
      {label : String} {instr : ParsedInstruction}
      (absent : Spec.LabelAbsent label labels)
      (tail : LocalScan rest (sourceLine + 1) (pc + instructionBytes)
        (labels ++ [(label, pc)]) (located ++ [(pc, instr)])
        outSourceLine outPc outLabels outLocated) :
      LocalScan ({ label? := some label, instr? := some instr } :: rest)
        sourceLine pc labels located outSourceLine outPc outLabels outLocated

theorem LocalScan.labelNames_mono
    {parsed : List ParsedLine} {sourceLine pc outSourceLine outPc : Nat}
    {labels outLabels : List (String × Nat)}
    {located outLocated : List (Nat × ParsedInstruction)}
    (scan : LocalScan parsed sourceLine pc labels located
      outSourceLine outPc outLabels outLocated) :
    ∀ {name}, name ∈ labelNames labels → name ∈ labelNames outLabels := by
  induction scan with
  | nil => exact fun hmem => hmem
  | blank tail ih => exact ih
  | instruction tail ih => exact ih
  | labelOnly absent tail ih =>
      intro name hmem
      apply ih
      rw [labelNames_append]
      exact List.mem_append_left _ hmem
  | labeledInstruction absent tail ih =>
      intro name hmem
      apply ih
      rw [labelNames_append]
      exact List.mem_append_left _ hmem

theorem LocalScan.labelNames_nodup
    {parsed : List ParsedLine} {sourceLine pc outSourceLine outPc : Nat}
    {labels outLabels : List (String × Nat)}
    {located outLocated : List (Nat × ParsedInstruction)}
    (scan : LocalScan parsed sourceLine pc labels located
      outSourceLine outPc outLabels outLocated)
    (initial : (labelNames labels).Nodup) :
    (labelNames outLabels).Nodup := by
  induction scan with
  | nil => exact initial
  | blank tail ih => exact ih initial
  | instruction tail ih => exact ih initial
  | labelOnly absent tail ih =>
      exact ih (labelNames_append_label_nodup initial absent)
  | labeledInstruction absent tail ih =>
      exact ih (labelNames_append_label_nodup initial absent)

theorem LocalScan.append
    {left right : List ParsedLine}
    {sourceLine pc middleSourceLine middlePc outSourceLine outPc : Nat}
    {labels middleLabels outLabels : List (String × Nat)}
    {located middleLocated outLocated : List (Nat × ParsedInstruction)}
    (leftScan : LocalScan left sourceLine pc labels located
      middleSourceLine middlePc middleLabels middleLocated)
    (rightScan : LocalScan right middleSourceLine middlePc
      middleLabels middleLocated outSourceLine outPc outLabels outLocated) :
    LocalScan (left ++ right) sourceLine pc labels located
      outSourceLine outPc outLabels outLocated := by
  induction leftScan with
  | nil => simpa using rightScan
  | blank tail ih => exact .blank (ih rightScan)
  | instruction tail ih => exact .instruction (ih rightScan)
  | labelOnly absent tail ih => exact .labelOnly absent (ih rightScan)
  | labeledInstruction absent tail ih =>
      exact .labeledInstruction absent (ih rightScan)

theorem LocalScan.frame
    {parsed : List ParsedLine} {sourceLine pc outSourceLine outPc : Nat}
    {labels outLabels : List (String × Nat)}
    {located outLocated : List (Nat × ParsedInstruction)}
    (scan : LocalScan parsed sourceLine pc labels located
      outSourceLine outPc outLabels outLocated)
    (sourceBase pcBase : Nat)
    (priorLabels : List (String × Nat))
    (priorLocated : List (Nat × ParsedInstruction))
    (disjoint : NamesDisjoint (labelNames priorLabels)
      (labelNames outLabels)) :
    LocalScan parsed (sourceBase + sourceLine) (pcBase + pc)
      (priorLabels ++ relocateLabels pcBase labels)
      (priorLocated ++ relocateLocated pcBase located)
      (sourceBase + outSourceLine) (pcBase + outPc)
      (priorLabels ++ relocateLabels pcBase outLabels)
      (priorLocated ++ relocateLocated pcBase outLocated) := by
  induction scan generalizing sourceBase pcBase priorLabels priorLocated with
  | nil => exact LocalScan.nil
  | blank tail ih =>
      apply LocalScan.blank
      simpa [Nat.add_assoc] using
        ih sourceBase pcBase priorLabels priorLocated disjoint
  | @instruction rest sourceLine pc outSourceLine outPc labels outLabels
      located outLocated instr tail ih =>
      apply LocalScan.instruction
      simpa [Nat.add_assoc, List.append_assoc, relocateLocated] using
        ih sourceBase pcBase priorLabels priorLocated disjoint
  | @labelOnly rest sourceLine pc outSourceLine outPc labels outLabels
      located outLocated label absent tail ih =>
      have hlabelOut : label ∈ labelNames outLabels := by
        apply tail.labelNames_mono
        simp [labelNames]
      have hprior : label ∉ labelNames priorLabels := by
        intro hmem
        exact disjoint label hmem hlabelOut
      have hlocal : label ∉ labelNames labels :=
        labelAbsent_iff_not_mem_labelNames.mp absent
      have habsent : Spec.LabelAbsent label
          (priorLabels ++ relocateLabels pcBase labels) := by
        apply labelAbsent_iff_not_mem_labelNames.mpr
        simp [hprior, hlocal]
      apply LocalScan.labelOnly habsent
      simpa [Nat.add_assoc, List.append_assoc, relocateLabels] using
        ih sourceBase pcBase priorLabels priorLocated disjoint
  | @labeledInstruction rest sourceLine pc outSourceLine outPc labels outLabels
      located outLocated label instr absent tail ih =>
      have hlabelOut : label ∈ labelNames outLabels := by
        apply tail.labelNames_mono
        simp [labelNames]
      have hprior : label ∉ labelNames priorLabels := by
        intro hmem
        exact disjoint label hmem hlabelOut
      have hlocal : label ∉ labelNames labels :=
        labelAbsent_iff_not_mem_labelNames.mp absent
      have habsent : Spec.LabelAbsent label
          (priorLabels ++ relocateLabels pcBase labels) := by
        apply labelAbsent_iff_not_mem_labelNames.mpr
        simp [hprior, hlocal]
      apply LocalScan.labeledInstruction habsent
      simpa [Nat.add_assoc, List.append_assoc, relocateLabels,
        relocateLocated] using
        ih sourceBase pcBase priorLabels priorLocated disjoint

theorem LocalScan.collectParsedLinesThen
    {parsed : List ParsedLine} {sourceLine pc outSourceLine outPc : Nat}
    {labels outLabels : List (String × Nat)}
    {located outLocated : List (Nat × ParsedInstruction)}
    (scan : LocalScan parsed sourceLine pc labels located
      outSourceLine outPc outLabels outLocated)
    (rest : List String) :
    Certificate.collectParsedLinesThen parsed rest sourceLine pc
      labels located =
    collectLines rest outSourceLine outPc outLabels outLocated := by
  induction scan with
  | nil => rfl
  | blank tail ih =>
      simpa [Certificate.collectParsedLinesThen, Bind.bind, Except.bind] using ih
  | instruction tail ih =>
      simpa [Certificate.collectParsedLinesThen, Bind.bind, Except.bind] using ih
  | labelOnly absent tail ih =>
      have hexists : labelExists _ _ = false :=
        labelExists_eq_false_iff.mpr
          (labelAbsent_iff_not_mem_labelNames.mp absent)
      simpa [Certificate.collectParsedLinesThen, hexists, Bind.bind,
        Except.bind] using ih
  | labeledInstruction absent tail ih =>
      have hexists : labelExists _ _ = false :=
        labelExists_eq_false_iff.mpr
          (labelAbsent_iff_not_mem_labelNames.mp absent)
      simpa [Certificate.collectParsedLinesThen, hexists, Bind.bind,
        Except.bind] using ih

theorem collectParsedLinesThen_eq_of_localScan
    {parsed : List ParsedLine} {lineCount byteCount : Nat}
    {labels : List (String × Nat)}
    {located : List (Nat × ParsedInstruction)}
    (scan : LocalScan parsed 0 0 [] []
      lineCount byteCount labels located)
    (rest : List String) (sourceLine basePC : Nat)
    (priorLabels : List (String × Nat))
    (priorLocated : List (Nat × ParsedInstruction))
    (disjoint : NamesDisjoint (labelNames priorLabels)
      (labelNames labels)) :
    collectParsedLinesThen parsed rest sourceLine basePC
      priorLabels priorLocated =
    collectLines rest (sourceLine + lineCount) (basePC + byteCount)
      (priorLabels ++ relocateLabels basePC labels)
      (priorLocated ++ relocateLocated basePC located) := by
  have framed := scan.frame sourceLine basePC priorLabels priorLocated disjoint
  simpa using framed.collectParsedLinesThen rest

theorem linesParse_append
    {leftLines rightLines : List String}
    {leftParsed rightParsed : List ParsedLine}
    (left : LinesParse leftLines leftParsed)
    (right : LinesParse rightLines rightParsed) :
    LinesParse (leftLines ++ rightLines) (leftParsed ++ rightParsed) := by
  induction left with
  | nil => simpa using right
  | cons head tail ih => exact .cons head ih

inductive InventoryMergeResult where
  | ok (names : List String)
  | duplicate (name : String)
  deriving Repr, DecidableEq

/-- A transparent two-pointer merge. The inputs are certified strictly sorted
by `Valid`; equality therefore detects exactly a cross-child duplicate. -/
def mergeInventories : List String → List String → InventoryMergeResult
  | [], right => .ok right
  | left, [] => .ok left
  | leftHead :: leftTail, rightHead :: rightTail =>
      if leftHead = rightHead then
        .duplicate leftHead
      else if leftHead < rightHead then
        match mergeInventories leftTail (rightHead :: rightTail) with
        | .ok names => .ok (leftHead :: names)
        | .duplicate name => .duplicate name
      else
        match mergeInventories (leftHead :: leftTail) rightTail with
        | .ok names => .ok (rightHead :: names)
        | .duplicate name => .duplicate name
termination_by left right => left.length + right.length

theorem mergeInventories_cons_left_ok {leftHead rightHead : String}
    {leftTail rightTail merged : List String}
    (notEqual : leftHead ≠ rightHead) (less : leftHead < rightHead)
    (tail : mergeInventories leftTail (rightHead :: rightTail) = .ok merged) :
    mergeInventories (leftHead :: leftTail) (rightHead :: rightTail) =
      .ok (leftHead :: merged) := by
  simp [mergeInventories, notEqual, less, tail]

theorem mergeInventories_cons_right_ok {leftHead rightHead : String}
    {leftTail rightTail merged : List String}
    (notEqual : leftHead ≠ rightHead) (notLess : ¬ leftHead < rightHead)
    (tail : mergeInventories (leftHead :: leftTail) rightTail = .ok merged) :
    mergeInventories (leftHead :: leftTail) (rightHead :: rightTail) =
      .ok (rightHead :: merged) := by
  simp [mergeInventories, notEqual, notLess, tail]

theorem mergeInventories_ok_mem {left right merged : List String}
    (success : mergeInventories left right = .ok merged) :
    ∀ name, name ∈ merged ↔ name ∈ left ∨ name ∈ right := by
  fun_induction mergeInventories left right generalizing merged <;>
    simp_all [or_assoc] <;> grind

theorem mergeInventories_duplicate_mem {left right : List String}
    {duplicate : String}
    (found : mergeInventories left right = .duplicate duplicate) :
    duplicate ∈ left ∧ duplicate ∈ right := by
  fun_induction mergeInventories left right generalizing duplicate <;>
    simp_all

def StrictlySorted (names : List String) : Prop :=
  names.Pairwise (fun left right => left < right)

theorem StrictlySorted.nodup {names : List String}
    (sorted : StrictlySorted names) : names.Nodup := by
  apply sorted.imp
  intro left right less equal
  subst right
  exact (String.lt_irrefl left) less

theorem StrictlySorted.cons_of_lt {head next : String} {tail : List String}
    (headNext : head < next) (tailSorted : StrictlySorted (next :: tail)) :
    StrictlySorted (head :: next :: tail) := by
  rw [StrictlySorted, List.pairwise_cons]
  constructor
  · intro value present
    rcases List.eq_or_mem_of_mem_cons present with equal | inTail
    · simpa [equal] using headNext
    · exact String.lt_trans headNext
        (List.rel_of_pairwise_cons tailSorted inTail)
  · exact tailSorted

theorem mergeInventories_ok_disjoint {left right merged : List String}
    (leftSorted : StrictlySorted left)
    (rightSorted : StrictlySorted right)
    (success : mergeInventories left right = .ok merged) :
    NamesDisjoint left right := by
  fun_induction mergeInventories left right generalizing merged <;>
    simp_all [StrictlySorted, NamesDisjoint] <;> grind

theorem mergeInventories_ok_sorted {left right merged : List String}
    (leftSorted : StrictlySorted left)
    (rightSorted : StrictlySorted right)
    (success : mergeInventories left right = .ok merged) :
    StrictlySorted merged := by
  fun_induction mergeInventories left right generalizing merged with
  | case1 => cases success; exact rightSorted
  | case2 => cases success; exact leftSorted
  | case3 => cases success
  | case4 leftHead leftTail rightHead rightTail hne hlt names hmerge ih =>
      cases success
      rw [StrictlySorted, List.pairwise_cons]
      constructor
      · intro name hmem
        rcases (mergeInventories_ok_mem hmerge name).mp hmem with
          hleft | hright
        · exact List.rel_of_pairwise_cons leftSorted hleft
        · rcases List.eq_or_mem_of_mem_cons hright with heq | hrightTail
          · subst name
            exact hlt
          · exact String.lt_trans hlt
              (List.rel_of_pairwise_cons rightSorted hrightTail)
      · exact ih leftSorted.tail rightSorted hmerge
  | case5 => cases success
  | case6 leftHead leftTail rightHead rightTail hne hnlt names hmerge ih =>
      cases success
      have hrightLeft : rightHead < leftHead := by grind
      rw [StrictlySorted, List.pairwise_cons]
      constructor
      · intro name hmem
        rcases (mergeInventories_ok_mem hmerge name).mp hmem with
          hleft | hrightTail
        · rcases List.eq_or_mem_of_mem_cons hleft with heq | hleftTail
          · subst name
            exact hrightLeft
          · exact String.lt_trans hrightLeft
              (List.rel_of_pairwise_cons leftSorted hleftTail)
        · exact List.rel_of_pairwise_cons rightSorted hrightTail
      · exact ih leftSorted rightSorted.tail hmerge
  | case7 => cases success

theorem mergeInventories_duplicate_not_disjoint {left right : List String}
    {duplicate : String}
    (found : mergeInventories left right = .duplicate duplicate) :
    ¬ NamesDisjoint left right := by
  intro disjoint
  have present := mergeInventories_duplicate_mem found
  exact disjoint duplicate present.1 present.2

theorem mergeInventories_complete {left right : List String}
    (leftSorted : StrictlySorted left)
    (rightSorted : StrictlySorted right)
    (notDisjoint : ¬ NamesDisjoint left right) :
    ∃ duplicate, mergeInventories left right = .duplicate duplicate := by
  cases resultEq : mergeInventories left right with
  | ok merged =>
      exact False.elim
        (notDisjoint (mergeInventories_ok_disjoint leftSorted rightSorted resultEq))
  | duplicate duplicate => exact ⟨duplicate, rfl⟩

theorem mergeInventories_ok_of_disjoint {left right : List String}
    (disjoint : NamesDisjoint left right) :
    ∃ merged, mergeInventories left right = .ok merged := by
  cases resultEq : mergeInventories left right with
  | ok merged => exact ⟨merged, rfl⟩
  | duplicate duplicate =>
      exact False.elim
        (mergeInventories_duplicate_not_disjoint resultEq disjoint)

structure RelocatableSummary where
  lines : List String
  parsed : List ParsedLine
  lineCount : Nat
  byteCount : Nat
  labels : List (String × Nat)
  located : List (Nat × ParsedInstruction)
  sortedNames : List String

def RelocatableSummary.combineWithInventory
    (left right : RelocatableSummary) (mergedNames : List String) :
    RelocatableSummary where
  lines := left.lines ++ right.lines
  parsed := left.parsed ++ right.parsed
  lineCount := left.lineCount + right.lineCount
  byteCount := left.byteCount + right.byteCount
  labels := left.labels ++ relocateLabels left.byteCount right.labels
  located := left.located ++ relocateLocated left.byteCount right.located
  sortedNames := mergedNames

def ExactInventory (summary : RelocatableSummary) : Prop :=
  ∀ name, name ∈ summary.sortedNames ↔ name ∈ labelNames summary.labels

structure Valid (summary : RelocatableSummary) : Prop where
  parses : LinesParse summary.lines summary.parsed
  scans : LocalScan summary.parsed 0 0 [] [] summary.lineCount
    summary.byteCount summary.labels summary.located
  lineCount_eq_lines : summary.lineCount = summary.lines.length
  lineCount_eq_parsed : summary.lineCount = summary.parsed.length
  byteCount_eq_located :
    summary.byteCount = instructionBytes * summary.located.length
  inventorySorted : StrictlySorted summary.sortedNames
  inventoryExact : ExactInventory summary

def CrossDisjoint (left right : RelocatableSummary) : Prop :=
  NamesDisjoint left.sortedNames right.sortedNames

def combine (left right : RelocatableSummary) :
    Except String RelocatableSummary :=
  match mergeInventories left.sortedNames right.sortedNames with
  | .ok merged => .ok (left.combineWithInventory right merged)
  | .duplicate duplicate => .error duplicate

theorem Valid.collect
    {summary : RelocatableSummary} (valid : Valid summary)
    (rest : List String) (sourceLine basePC : Nat)
    (priorLabels : List (String × Nat))
    (priorLocated : List (Nat × ParsedInstruction))
    (priorDisjoint : NamesDisjoint (labelNames priorLabels)
      summary.sortedNames) :
    collectLines (summary.lines ++ rest) sourceLine basePC
      priorLabels priorLocated =
    collectLines rest (sourceLine + summary.lineCount)
      (basePC + summary.byteCount)
      (priorLabels ++ relocateLabels basePC summary.labels)
      (priorLocated ++ relocateLocated basePC summary.located) := by
  rw [Certificate.collectLines_append_eq_collectParsedLinesThen valid.parses]
  apply collectParsedLinesThen_eq_of_localScan valid.scans
  intro name hprior hsummary
  exact priorDisjoint name hprior (valid.inventoryExact name |>.mpr hsummary)

theorem Valid.labelNames_nodup
    {summary : RelocatableSummary} (valid : Valid summary) :
    (labelNames summary.labels).Nodup :=
  valid.scans.labelNames_nodup (by simp [labelNames])

theorem Valid.inventoryNodup
    {summary : RelocatableSummary} (valid : Valid summary) :
    summary.sortedNames.Nodup :=
  valid.inventorySorted.nodup

theorem Valid.crossDisjoint_of_merge
    {left right : RelocatableSummary} (leftValid : Valid left)
    (rightValid : Valid right) {merged : List String}
    (success : mergeInventories left.sortedNames right.sortedNames =
      .ok merged) :
    CrossDisjoint left right :=
  mergeInventories_ok_disjoint leftValid.inventorySorted
    rightValid.inventorySorted success

theorem Valid.combineWithInventory
    {left right : RelocatableSummary} (leftValid : Valid left)
    (rightValid : Valid right) {merged : List String}
    (success : mergeInventories left.sortedNames right.sortedNames =
      .ok merged) :
    Valid (left.combineWithInventory right merged) := by
  have inventoryDisjoint : NamesDisjoint left.sortedNames right.sortedNames :=
    leftValid.crossDisjoint_of_merge rightValid success
  have labelDisjoint : NamesDisjoint (labelNames left.labels)
      (labelNames right.labels) := by
    intro name hleft hright
    exact inventoryDisjoint name
      (leftValid.inventoryExact name |>.mpr hleft)
      (rightValid.inventoryExact name |>.mpr hright)
  have rightFramedRaw := rightValid.scans.frame left.lineCount left.byteCount
    left.labels left.located labelDisjoint
  have rightFramed : LocalScan right.parsed left.lineCount left.byteCount
      left.labels left.located (left.lineCount + right.lineCount)
      (left.byteCount + right.byteCount)
      (left.labels ++ relocateLabels left.byteCount right.labels)
      (left.located ++ relocateLocated left.byteCount right.located) := by
    simpa using rightFramedRaw
  refine {
    parses := linesParse_append leftValid.parses rightValid.parses
    scans := ?_
    lineCount_eq_lines := ?_
    lineCount_eq_parsed := ?_
    byteCount_eq_located := ?_
    inventorySorted := mergeInventories_ok_sorted leftValid.inventorySorted
      rightValid.inventorySorted success
    inventoryExact := ?_
  }
  · simpa [RelocatableSummary.combineWithInventory] using
      leftValid.scans.append rightFramed
  · simp [RelocatableSummary.combineWithInventory,
      leftValid.lineCount_eq_lines, rightValid.lineCount_eq_lines]
  · simp [RelocatableSummary.combineWithInventory,
      leftValid.lineCount_eq_parsed, rightValid.lineCount_eq_parsed]
  · simp [RelocatableSummary.combineWithInventory,
      leftValid.byteCount_eq_located, rightValid.byteCount_eq_located,
      relocateLocated, Nat.mul_add]
  · intro name
    change name ∈ merged ↔ name ∈
      labelNames (left.labels ++ relocateLabels left.byteCount right.labels)
    rw [mergeInventories_ok_mem success]
    simp only [labelNames_append,
      labelNames_relocateLabels, List.mem_append]
    rw [leftValid.inventoryExact name, rightValid.inventoryExact name]

theorem Valid.combine
    {left right : RelocatableSummary} (leftValid : Valid left)
    (rightValid : Valid right) (disjoint : CrossDisjoint left right) :
    ∃ combined, combine left right = .ok combined ∧ Valid combined := by
  rcases mergeInventories_ok_of_disjoint disjoint with ⟨merged, success⟩
  refine ⟨left.combineWithInventory right merged, ?_, ?_⟩
  · unfold Relocatable.combine
    rw [success]
  · exact leftValid.combineWithInventory rightValid success

end Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Relocatable
