import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Loader

namespace Ghot
namespace LTS
namespace QfAbv

open _root_.Ghot.QfAbv

namespace Examples
namespace TinyMemory
namespace Programmable
namespace Loader

/-- Pointwise installation of a byte list at consecutive addresses. -/
def BytesAt (mem : Mem) (base : Addr) (bytes : List Byte) : Prop :=
  forall (i : Nat) (hi : i < bytes.length),
    mem (byteAddr base i) = bytes.get ⟨i, hi⟩

/-- Distinct offsets in the code range denote distinct architectural addresses. -/
def CodeAddressesInjective (base : Addr) (len : Nat) : Prop :=
  forall (i : Nat), i < len -> forall (j : Nat), j < len ->
    byteAddr base i = byteAddr base j -> i = j

/-- The mathematical code interval does not cross the architectural address modulus. -/
def CodeRangeNoWrap (base : Addr) (len : Nat) : Prop :=
  base.toNat + len <= 2 ^ addrWidth

/-- Every explicit data override misses every code address. -/
def CodeBytesPreserved (bytes : List Byte) (opts : LoadOptions) : Prop :=
  forall d, d ∈ opts.data -> Not (d.addr ∈ codeAddresses opts.base bytes.length)

@[simp] theorem codeAddresses_zero (base : Addr) :
    codeAddresses base 0 = [] := rfl

@[simp] theorem codeAddresses_succ (base : Addr) (len : Nat) :
    codeAddresses base (len + 1) =
      codeAddresses base len ++ [byteAddr base len] := rfl

theorem codeAddresses_eq_map_range (base : Addr) (len : Nat) :
    codeAddresses base len = (List.range len).map (byteAddr base) := by
  induction len with
  | zero => rfl
  | succ len ih => simp [codeAddresses, ih, List.range_succ]

theorem byteAddr_mem_codeAddresses (base : Addr) {len i : Nat} (hi : i < len) :
    byteAddr base i ∈ codeAddresses base len := by
  rw [codeAddresses_eq_map_range]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem mem_codeAddresses_iff {base addr : Addr} {len : Nat} :
    addr ∈ codeAddresses base len <->
      exists i, i < len /\ addr = byteAddr base i := by
  rw [codeAddresses_eq_map_range]
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact ⟨i, List.mem_range.mp hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem addrIn_eq_true_iff {addr : Addr} {addrs : List Addr} :
    addrIn addr addrs = true <-> addr ∈ addrs := by
  induction addrs with
  | nil => simp [addrIn]
  | cons head rest ih =>
      by_cases h : addr = head
      · subst head
        simp [addrIn]
      · have h' : head ≠ addr := Ne.symm h
        simp [addrIn, h, h', ih]

theorem firstOverlap?_eq_none_iff {code : List Addr} {data : List DataOverride} :
    firstOverlap? code data = none <->
      forall d, d ∈ data -> Not (d.addr ∈ code) := by
  induction data with
  | nil => simp [firstOverlap?]
  | cons d rest ih =>
      by_cases hmem : d.addr ∈ code
      · have hin : addrIn d.addr code = true := addrIn_eq_true_iff.mpr hmem
        simp [firstOverlap?, hin, hmem]
      · have hin : addrIn d.addr code = false := by
          apply Bool.eq_false_iff.mpr
          intro htrue
          exact hmem (addrIn_eq_true_iff.mp htrue)
        simp [firstOverlap?, hin, hmem, ih]

theorem codeRangeNoWrap_injective {base : Addr} {len : Nat}
    (h : CodeRangeNoWrap base len) :
    CodeAddressesInjective base len := by
  intro i hi j hj heq
  have hiCap : i < 2 ^ addrWidth := by
    unfold CodeRangeNoWrap at h
    omega
  have hjCap : j < 2 ^ addrWidth := by
    unfold CodeRangeNoWrap at h
    omega
  have hbaseI : base.toNat + i < 2 ^ addrWidth := by
    unfold CodeRangeNoWrap at h
    omega
  have hbaseJ : base.toNat + j < 2 ^ addrWidth := by
    unfold CodeRangeNoWrap at h
    omega
  have htoNatI : (byteAddr base i).toNat = base.toNat + i := by
    have hiMod : i % 2 ^ 32 = i :=
      Nat.mod_eq_of_lt (by simpa [addrWidth] using hiCap)
    have hsumMod : (base.toNat + i) % 2 ^ 32 = base.toNat + i :=
      Nat.mod_eq_of_lt (by simpa [addrWidth] using hbaseI)
    simp only [byteAddr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [hiMod, hsumMod]
  have htoNatJ : (byteAddr base j).toNat = base.toNat + j := by
    have hjMod : j % 2 ^ 32 = j :=
      Nat.mod_eq_of_lt (by simpa [addrWidth] using hjCap)
    have hsumMod : (base.toNat + j) % 2 ^ 32 = base.toNat + j :=
      Nat.mod_eq_of_lt (by simpa [addrWidth] using hbaseJ)
    simp only [byteAddr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [hjMod, hsumMod]
  have htoNat := congrArg BitVec.toNat heq
  rw [htoNatI, htoNatJ] at htoNat
  omega

/-- A byte installation preserves every address outside its written range. -/
theorem writeBytes_frame {mem : Mem} {base addr : Addr}
    {bytes : List Byte} {offset : Nat}
    (hmiss : forall i, i < bytes.length -> addr ≠ byteAddr base (offset + i)) :
    writeBytes mem base bytes offset addr = mem addr := by
  induction bytes generalizing mem offset with
  | nil => rfl
  | cons byte rest ih =>
      have htail :
          writeBytes (Eval.memStore mem (byteAddr base offset) byte) base rest
              (offset + 1) addr =
            Eval.memStore mem (byteAddr base offset) byte addr := by
        apply ih
        intro i hi
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          hmiss (i + 1) (by simpa using Nat.succ_lt_succ hi)
      rw [writeBytes, htail]
      have hhead := hmiss 0 (by simp)
      have hhead' : addr ≠ byteAddr base offset := by simpa using hhead
      simp [Eval.memStore, hhead']

/-- Lookup of an installed byte, under the necessary no-wrap/no-alias premise. -/
theorem writeBytes_get {mem : Mem} {base : Addr}
    {bytes : List Byte} {offset i : Nat}
    (hi : i < bytes.length)
    (hinjective : forall j, j < bytes.length ->
      byteAddr base (offset + j) = byteAddr base (offset + i) -> j = i) :
    writeBytes mem base bytes offset (byteAddr base (offset + i)) =
      bytes.get ⟨i, hi⟩ := by
  induction bytes generalizing mem offset i with
  | nil => simp at hi
  | cons byte rest ih =>
      cases i with
      | zero =>
          have htail :
              writeBytes (Eval.memStore mem (byteAddr base offset) byte) base rest
                  (offset + 1) (byteAddr base offset) =
                Eval.memStore mem (byteAddr base offset) byte (byteAddr base offset) := by
            apply writeBytes_frame
            intro j hj heq
            have hbad := hinjective (j + 1) (by simpa using Nat.succ_lt_succ hj) (by
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using heq.symm)
            omega
          simpa [writeBytes, Eval.memStore] using htail
      | succ i =>
          have hi' : i < rest.length := by simpa using hi
          have hinjective' : forall j, j < rest.length ->
              byteAddr base ((offset + 1) + j) =
                byteAddr base ((offset + 1) + i) -> j = i := by
            intro j hj heq
            have h := hinjective (j + 1) (by simpa using Nat.succ_lt_succ hj) (by
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using heq)
            omega
          simpa [writeBytes, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            ih (mem := Eval.memStore mem (byteAddr base offset) byte)
              (offset := offset + 1) (i := i) hi' hinjective'

/-- Data overrides preserve an address missed by every override. -/
theorem applyDataOverrides_frame {mem : Mem}
    {data : List DataOverride} {addr : Addr}
    (hmiss : forall d, d ∈ data -> addr ≠ d.addr) :
    applyDataOverrides mem data addr = mem addr := by
  induction data generalizing mem with
  | nil => rfl
  | cons d rest ih =>
      have htail := ih (mem := Eval.memStore mem d.addr d.value) (by
        intro e he
        exact hmiss e (by simp [he]))
      rw [show applyDataOverrides mem (d :: rest) =
          applyDataOverrides (Eval.memStore mem d.addr d.value) rest by rfl,
        htail]
      have hhead := hmiss d (by simp)
      simp [Eval.memStore, hhead]

/-- A consistently repeated override determines the final value at its address. -/
theorem applyDataOverrides_lookup {mem : Mem}
    {data : List DataOverride} {addr : Addr} {value : Byte}
    (hhit : exists d, d ∈ data /\ d.addr = addr)
    (hconsistent : forall d, d ∈ data -> d.addr = addr -> d.value = value) :
    applyDataOverrides mem data addr = value := by
  induction data generalizing mem with
  | nil => simp at hhit
  | cons d rest ih =>
      by_cases htail : exists e, e ∈ rest /\ e.addr = addr
      · exact ih (mem := Eval.memStore mem d.addr d.value) htail (by
          intro e he heq
          exact hconsistent e (by simp [he]) heq)
      · have hdaddr : d.addr = addr := by
          obtain ⟨e, he, heq⟩ := hhit
          rcases List.mem_cons.mp he with rfl | heRest
          · exact heq
          · exact False.elim (htail ⟨e, heRest, heq⟩)
        have hframe := applyDataOverrides_frame
          (mem := Eval.memStore mem d.addr d.value) (data := rest) (addr := addr) (by
            intro e he hEq
            exact htail ⟨e, he, hEq.symm⟩)
        rw [show applyDataOverrides mem (d :: rest) =
            applyDataOverrides (Eval.memStore mem d.addr d.value) rest by rfl,
          hframe]
        have hdvalue := hconsistent d (by simp) hdaddr
        simp [Eval.memStore, hdaddr, hdvalue]

theorem writeBytes_bytesAt {mem : Mem} {base : Addr} {bytes : List Byte}
    (hinjective : CodeAddressesInjective base bytes.length) :
    BytesAt (writeBytes mem base bytes 0) base bytes := by
  intro i hi
  simpa using writeBytes_get (mem := mem) (base := base) (bytes := bytes)
    (offset := 0) (i := i) hi (by
      intro j hj heq
      exact hinjective j hj i hi (by simpa using heq))

theorem applyDataOverrides_preserves_bytesAt {mem : Mem} {base : Addr}
    {bytes : List Byte} {data : List DataOverride}
    (hbytes : BytesAt mem base bytes)
    (hpreserved : forall d, d ∈ data ->
      Not (d.addr ∈ codeAddresses base bytes.length)) :
    BytesAt (applyDataOverrides mem data) base bytes := by
  intro i hi
  rw [applyDataOverrides_frame]
  · exact hbytes i hi
  · intro d hd heq
    exact hpreserved d hd (heq.symm ▸ byteAddr_mem_codeAddresses base hi)

theorem loadBytes_mem {bytes : List Byte} {opts : LoadOptions}
    {loaded : LoadedProgram}
    (hload : loadBytes bytes opts = .ok loaded) :
    loaded.mem = applyDataOverrides (writeBytes zeroMem opts.base bytes 0) opts.data := by
  unfold loadBytes at hload
  by_cases hmisaligned : pcAligned opts.entry = false
  · simp [hmisaligned] at hload
  · simp only [hmisaligned] at hload
    cases hoverlap : firstOverlap? (codeAddresses opts.base bytes.length) opts.data with
    | none =>
        simp [hoverlap] at hload
        subst loaded
        rfl
    | some addr =>
        by_cases hallow : opts.allowCodeDataOverlap = true
        · simp [hoverlap, hallow] at hload
          subst loaded
          rfl
        · simp [hoverlap, hallow] at hload

theorem loadBytes_bytesAt {bytes : List Byte} {opts : LoadOptions}
    {loaded : LoadedProgram}
    (hload : loadBytes bytes opts = .ok loaded)
    (hinjective : CodeAddressesInjective opts.base bytes.length)
    (hpreserved : CodeBytesPreserved bytes opts) :
    BytesAt loaded.mem opts.base bytes := by
  rw [loadBytes_mem hload]
  exact applyDataOverrides_preserves_bytesAt
    (writeBytes_bytesAt hinjective) hpreserved

theorem loadBytes_noOverlap_of_disallowed {bytes : List Byte} {opts : LoadOptions}
    {loaded : LoadedProgram}
    (hallow : opts.allowCodeDataOverlap = false)
    (hload : loadBytes bytes opts = .ok loaded) :
    firstOverlap? (codeAddresses opts.base bytes.length) opts.data = none := by
  unfold loadBytes at hload
  by_cases hentry : pcAligned opts.entry = false
  · simp [hentry] at hload
  · simp only [hentry] at hload
    cases hoverlap : firstOverlap? (codeAddresses opts.base bytes.length) opts.data with
    | none => rfl
    | some addr => simp [hoverlap, hallow] at hload

theorem loadBytes_bytesAt_of_overlap_disallowed {bytes : List Byte}
    {opts : LoadOptions} {loaded : LoadedProgram}
    (hload : loadBytes bytes { opts with allowCodeDataOverlap := false } = .ok loaded)
    (hinjective : CodeAddressesInjective opts.base bytes.length) :
    BytesAt loaded.mem opts.base bytes := by
  apply loadBytes_bytesAt hload
  · simpa using hinjective
  · have hnone := loadBytes_noOverlap_of_disallowed
      (bytes := bytes) (opts := { opts with allowCodeDataOverlap := false })
      (loaded := loaded) rfl hload
    simpa [CodeBytesPreserved] using
      (firstOverlap?_eq_none_iff.mp hnone)

end Loader
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
