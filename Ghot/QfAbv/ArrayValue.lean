import Ghot.QfAbv.Ast
import Std.Data.HashMap
import Std.Data.HashMap.Lemmas

namespace Ghot
namespace QfAbv

/-- Executable SMT-array value used by the fast evaluator backend.

`ArrayValue` is a runtime carrier, not a new expression language: `default`
represents the constant-array base and `overrides` records concrete-key stores.
Raw `Std.HashMap` details stay behind this API. -/
structure ArrayValue (iw vw : Nat) where
  default : BitVec vw
  overrides : Std.HashMap (BitVec iw) (BitVec vw)

namespace ArrayValue

/-- Constant array runtime value. -/
def const {iw vw : Nat} (default : BitVec vw) : ArrayValue iw vw :=
  { default := default, overrides := ∅ }

/-- Lookup a concrete key in an executable array value. -/
@[inline] def select {iw vw : Nat} (arr : ArrayValue iw vw) (key : BitVec iw) : BitVec vw :=
  arr.overrides.getD key arr.default

/-- Store a concrete key/value override in an executable array value. -/
@[inline] def store {iw vw : Nat} (arr : ArrayValue iw vw)
    (key : BitVec iw) (value : BitVec vw) : ArrayValue iw vw :=
  { arr with overrides := arr.overrides.insert key value }

/-- BV64 half-open range membership, expressed by unsigned modular offset. -/
@[inline] def inRange (address base count : BitVec 64) : Bool :=
  (address - base).ult count

@[inline] def translateAddress (destination source address : BitVec 64) : BitVec 64 :=
  destination + (address - source)

private def copyEntry (destination source count : BitVec 64)
    (entry : BitVec 64 × BitVec 8) : Option (BitVec 64 × BitVec 8) :=
  if inRange entry.1 source count then
    some (translateAddress destination source entry.1, entry.2)
  else
    none

private def copiedEntries (overrides : Std.HashMap (BitVec 64) (BitVec 8))
    (destination source count : BitVec 64) : List (BitVec 64 × BitVec 8) :=
  overrides.toList.filterMap (copyEntry destination source count)

private def copiedOverrides (overrides : Std.HashMap (BitVec 64) (BitVec 8))
    (destination source count : BitVec 64) : Std.HashMap (BitVec 64) (BitVec 8) :=
  Std.HashMap.ofList (copiedEntries overrides destination source count)

private theorem translateAddress_injective (destination source : BitVec 64) :
    Function.Injective (translateAddress destination source) := by
  intro left right h
  have h' := congrArg (fun address => source + (address - destination)) h
  simpa [translateAddress, BitVec.add_comm, BitVec.add_sub_cancel,
    BitVec.sub_add_cancel] using h'

@[simp] private theorem translateAddress_inverse (destination source address : BitVec 64) :
    source + (translateAddress destination source address - destination) = address := by
  unfold translateAddress
  have hoffset : destination + (address - source) - destination = address - source := by
    rw [BitVec.add_comm destination, BitVec.add_sub_cancel]
  rw [hoffset, BitVec.add_comm source, BitVec.sub_add_cancel]

@[simp] private theorem translateAddress_source_inverse
    (destination source address : BitVec 64) :
    translateAddress destination source (source + (address - destination)) = address := by
  unfold translateAddress
  have hoffset : source + (address - destination) - source = address - destination := by
    rw [BitVec.add_comm source, BitVec.add_sub_cancel]
  rw [hoffset, BitVec.add_comm destination, BitVec.sub_add_cancel]

@[simp] private theorem inRange_translateAddress (destination source count address : BitVec 64) :
    inRange (translateAddress destination source address) destination count =
      inRange address source count := by
  unfold inRange translateAddress
  have hoffset : destination + (address - source) - destination = address - source := by
    rw [BitVec.add_comm destination, BitVec.add_sub_cancel]
  rw [hoffset]

private theorem copyEntry_some (destination source count : BitVec 64)
    (entry output : BitVec 64 × BitVec 8)
    (h : copyEntry destination source count entry = some output) :
    output = (translateAddress destination source entry.1, entry.2) ∧
      inRange entry.1 source count = true := by
  unfold copyEntry at h
  split at h
  · simp_all
  · simp_all

private theorem copiedEntries_distinct
    (overrides : Std.HashMap (BitVec 64) (BitVec 8))
    (destination source count : BitVec 64) :
    (copiedEntries overrides destination source count).Pairwise
      (fun left right => (left.1 == right.1) = false) := by
  rw [copiedEntries, List.pairwise_filterMap]
  refine Std.HashMap.distinct_keys_toList.imp ?_
  intro left right hdistinct left' hleft right' hright
  have hleft' := (copyEntry_some destination source count left left' hleft).1
  have hright' := (copyEntry_some destination source count right right' hright).1
  rw [hleft', hright']
  apply Bool.eq_false_iff.mpr
  intro heq
  apply Bool.eq_false_iff.mp hdistinct
  exact beq_iff_eq.mpr
    (translateAddress_injective destination source (eq_of_beq heq))

private theorem copiedEntries_member_source
    (overrides : Std.HashMap (BitVec 64) (BitVec 8))
    (destination source count : BitVec 64)
    {address : BitVec 64} {value : BitVec 8}
    (h : (address, value) ∈ copiedEntries overrides destination source count) :
    (source + (address - destination), value) ∈ overrides.toList ∧
      inRange address destination count = true := by
  rw [copiedEntries, List.mem_filterMap] at h
  rcases h with ⟨entry, hentry, hcopy⟩
  have hshape := copyEntry_some destination source count entry (address, value) hcopy
  rcases hshape with ⟨hshape, hrange⟩
  injection hshape with haddress hvalue
  subst address
  subst value
  constructor
  · simpa only [translateAddress_inverse] using hentry
  · simpa only [inRange_translateAddress] using hrange

private theorem copiedEntries_member_of_source
    (overrides : Std.HashMap (BitVec 64) (BitVec 8))
    (destination source count address : BitVec 64) (value : BitVec 8)
    (hentry : (source + (address - destination), value) ∈ overrides.toList)
    (hrange : inRange address destination count = true) :
    (address, value) ∈ copiedEntries overrides destination source count := by
  rw [copiedEntries, List.mem_filterMap]
  refine ⟨(source + (address - destination), value), hentry, ?_⟩
  have hsourceRange :
      inRange (source + (address - destination)) source count = true := by
    simpa [translateAddress] using
      (inRange_translateAddress source destination count address).trans hrange
  simp [copyEntry, hsourceRange]

private theorem copiedOverrides_getD
    (overrides : Std.HashMap (BitVec 64) (BitVec 8))
    (destination source count address : BitVec 64) (fallback : BitVec 8) :
    (copiedOverrides overrides destination source count).getD address fallback =
      if inRange address destination count then
        overrides.getD (source + (address - destination)) fallback
      else
        fallback := by
  by_cases hrange : inRange address destination count = true
  · simp only [hrange, if_true]
    cases hlookup : overrides[source + (address - destination)]? with
    | none =>
        have hcontains :
            ((copiedEntries overrides destination source count).map Prod.fst).contains
              address = false := by
          apply Bool.eq_false_iff.mpr
          intro hcontains
          have hmem := List.contains_iff_mem.mp hcontains
          rcases List.mem_map.mp hmem with ⟨entry, hentry, heq⟩
          have hsource := (copiedEntries_member_source overrides destination source count hentry).1
          rw [heq] at hsource
          have hsome := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hsource
          simp [hlookup] at hsome
        rw [copiedOverrides, Std.HashMap.getD_ofList_of_contains_eq_false hcontains]
        simp [Std.HashMap.getD_eq_getD_getElem?, hlookup]
    | some value =>
        have hentry :
            (source + (address - destination), value) ∈ overrides.toList :=
          Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hlookup
        have hcopied := copiedEntries_member_of_source overrides destination source count
          address value hentry hrange
        rw [copiedOverrides,
          Std.HashMap.getD_ofList_of_mem (k_beq := by simp)
            (copiedEntries_distinct overrides destination source count) hcopied]
        simp [Std.HashMap.getD_eq_getD_getElem?, hlookup]
  · have hrangeFalse : inRange address destination count = false := by
      cases h : inRange address destination count <;> simp_all
    simp only [hrangeFalse]
    have hcontains :
        ((copiedEntries overrides destination source count).map Prod.fst).contains
          address = false := by
      apply Bool.eq_false_iff.mpr
      intro hcontains
      have hmem := List.contains_iff_mem.mp hcontains
      rcases List.mem_map.mp hmem with ⟨entry, hentry, heq⟩
      have hcopied := copiedEntries_member_source overrides destination source count hentry
      rw [heq, hrangeFalse] at hcopied
      simp at hcopied
    exact Std.HashMap.getD_ofList_of_contains_eq_false hcontains

/-- Rebuild the finite override map for a snapshot copy. Work is proportional
to the number of overrides, never to the numeric copy count. -/
def memcpyOverrides (overrides : Std.HashMap (BitVec 64) (BitVec 8))
    (destination source count : BitVec 64) : Std.HashMap (BitVec 64) (BitVec 8) :=
  let outside := overrides.filter fun address _ => !inRange address destination count
  outside ∪ copiedOverrides overrides destination source count

/-- Exact executable snapshot copy for BV64-addressed BV8 memory. -/
def memcpy (arr : ArrayValue 64 8) (destination source count : BitVec 64) :
    ArrayValue 64 8 :=
  { default := arr.default
    overrides := memcpyOverrides arr.overrides destination source count }

/-- Extensional denotation of an executable array value. -/
def denote {iw vw : Nat} (arr : ArrayValue iw vw) : BitVec iw → BitVec vw :=
  fun key => select arr key

@[simp] theorem select_const {iw vw : Nat} (default : BitVec vw) (key : BitVec iw) :
    select (const (iw := iw) default) key = default := by
  simp [select, const]

@[simp] theorem select_store_same {iw vw : Nat} (arr : ArrayValue iw vw)
    (key : BitVec iw) (value : BitVec vw) :
    select (store arr key value) key = value := by
  simp [select, store]

@[simp] theorem select_store_other {iw vw : Nat} (arr : ArrayValue iw vw)
    {stored key : BitVec iw} (value : BitVec vw) (h : key ≠ stored) :
    select (store arr stored value) key = select arr key := by
  have hbeq : (stored == key) = false := by
    apply Bool.eq_false_iff.mpr
    intro heq
    exact h (eq_of_beq heq).symm
  simp [select, store, Std.HashMap.getD_insert, hbeq]

/-- Pointwise store law for the extensional denotation. -/
theorem denote_store_apply {iw vw : Nat} (arr : ArrayValue iw vw)
    (key query : BitVec iw) (value : BitVec vw) :
    denote (store arr key value) query =
      if query = key then value else denote arr query := by
  by_cases h : query = key
  · subst query
    simp [denote]
  · change select (store arr key value) query =
      (if query = key then value else select arr query)
    rw [select_store_other arr value h]
    simp [h]

/-- Functional store law for the extensional denotation. -/
theorem denote_store {iw vw : Nat} (arr : ArrayValue iw vw)
    (key : BitVec iw) (value : BitVec vw) :
    denote (store arr key value) =
      (fun query => if query = key then value else denote arr query) := by
  funext query
  exact denote_store_apply arr key query value

/-- The finite-map implementation has exactly the pointwise snapshot-copy
denotation. -/
theorem denote_memcpy_apply (arr : ArrayValue 64 8)
    (destination source count address : BitVec 64) :
    denote (memcpy arr destination source count) address =
      if inRange address destination count then
        denote arr (source + (address - destination))
      else
        denote arr address := by
  change (memcpyOverrides arr.overrides destination source count).getD address arr.default = _
  rw [memcpyOverrides, Std.HashMap.getD_union,
    copiedOverrides_getD arr.overrides destination source count address]
  by_cases hrange : inRange address destination count = true
  · have houtside :
        (arr.overrides.filter fun key _ => !inRange key destination count).getD
            address arr.default = arr.default := by
      rw [Std.HashMap.getD_filter']
      simp [hrange]
    simp only [hrange, if_true, houtside]
    rfl
  · have hrangeFalse : inRange address destination count = false := by
      cases h : inRange address destination count <;> simp_all
    have houtside :
        (arr.overrides.filter fun key _ => !inRange key destination count).getD
            address arr.default = arr.overrides.getD address arr.default := by
      rw [Std.HashMap.getD_filter', Std.HashMap.getD_eq_getD_getElem?]
      rw [hrangeFalse]
      cases arr.overrides[address]? <;> rfl
    simp only [hrangeFalse, houtside]
    rfl

@[simp] theorem denote_memcpy_zero (arr : ArrayValue 64 8)
    (destination source address : BitVec 64) :
    denote (memcpy arr destination source 0#64) address = denote arr address := by
  rw [denote_memcpy_apply]
  simp [inRange, BitVec.ult]

theorem denote_memcpy_inside (arr : ArrayValue 64 8)
    (destination source count address : BitVec 64)
    (h : inRange address destination count = true) :
    denote (memcpy arr destination source count) address =
      denote arr (source + (address - destination)) := by
  rw [denote_memcpy_apply]
  simp [h]

theorem denote_memcpy_outside (arr : ArrayValue 64 8)
    (destination source count address : BitVec 64)
    (h : inRange address destination count = false) :
    denote (memcpy arr destination source count) address = denote arr address := by
  rw [denote_memcpy_apply]
  simp [h]

end ArrayValue

end QfAbv
end Ghot
