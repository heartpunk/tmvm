import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Encoding

/-!
Generic whole-program byte encoding for programmable TinyMemory.

This module is independent of the textual assembler, loader, concrete executor,
and self-host certificate layers. It provides the exact four-byte layout used by
those downstream components.
-/

namespace Ghot
namespace LTS
namespace QfAbv
namespace Examples
namespace TinyMemory
namespace Programmable
namespace Encoding
namespace Program

/-- Read one four-byte instruction record at an arbitrary byte offset. -/
def instructionAt (bytes : List Byte) (pc : Nat) : Option InstrBytes :=
  match bytes[pc]?, bytes[pc + 1]?, bytes[pc + 2]?, bytes[pc + 3]? with
  | some op, some a, some b, some c => some { op, a, b, c }
  | _, _, _, _ => none

/-- Encode a primitive program by concatenating its four-byte records. -/
def encode : List PrimitiveInstruction -> List Byte
  | [] => []
  | p :: rest => (encodePrimitive p).toList ++ encode rest

@[simp] theorem instrBytes_toList_length (instr : InstrBytes) :
    instr.toList.length = 4 := by
  cases instr
  rfl

@[simp] theorem encode_length (program : List PrimitiveInstruction) :
    (encode program).length = 4 * program.length := by
  induction program with
  | nil => rfl
  | cons p rest ih =>
      simp [encode, ih, Nat.mul_succ, Nat.add_comm]

/-- Pointwise consequences of a successful generic instruction lookup. -/
structure InstructionAtFacts (bytes : List Byte) (pc : Nat)
    (instr : InstrBytes) : Prop where
  op : bytes[pc]? = some instr.op
  a : bytes[pc + 1]? = some instr.a
  b : bytes[pc + 2]? = some instr.b
  c : bytes[pc + 3]? = some instr.c

theorem instructionAt_facts {bytes : List Byte} {pc : Nat}
    {instr : InstrBytes}
    (h : instructionAt bytes pc = some instr) :
    InstructionAtFacts bytes pc instr := by
  unfold instructionAt at h
  generalize hop : bytes[pc]? = op at h
  generalize ha : bytes[pc + 1]? = a at h
  generalize hb : bytes[pc + 2]? = b at h
  generalize hc : bytes[pc + 3]? = c at h
  cases op <;> cases a <;> cases b <;> cases c <;> simp_all
  subst instr
  constructor <;> simp_all

theorem instructionAt_eq_none_of_short {bytes : List Byte} {pc : Nat}
    (hshort : bytes.length <= pc + 3) :
    instructionAt bytes pc = none := by
  have hnot : Not (pc + 3 < bytes.length) := Nat.not_lt_of_ge hshort
  have hc : bytes[pc + 3]? = none := by simp [hnot]
  unfold instructionAt
  rw [hc]
  simp

private theorem instructionAt_cons_shift (p : PrimitiveInstruction)
    (rest : List PrimitiveInstruction) (pc : Nat) :
    instructionAt (encode (p :: rest)) (4 + pc) =
      instructionAt (encode rest) pc := by
  cases henc : encodePrimitive p
  simp [encode, instructionAt, InstrBytes.toList,
    Nat.add_comm, Nat.add_left_comm]

theorem instructionAt_encode_getElem? (program : List PrimitiveInstruction)
    (i : Nat) :
    instructionAt (encode program) (4 * i) =
      (program[i]?).map encodePrimitive := by
  induction program generalizing i with
  | nil => simp [encode, instructionAt]
  | cons p rest ih =>
      cases i with
      | zero => simp [encode, instructionAt, InstrBytes.toList]
      | succ i =>
          rw [Nat.mul_succ, Nat.add_comm (4 * i) 4,
            instructionAt_cons_shift]
          simpa using ih i

theorem instructionAt_encode_get (program : List PrimitiveInstruction)
    (i : Nat) (hi : i < program.length) :
    instructionAt (encode program) (4 * i) =
      some (encodePrimitive (program.get ⟨i, hi⟩)) := by
  simpa [hi] using instructionAt_encode_getElem? program i

/-- Cached exact, length, and instruction-position views of a program image.

Only `exact` is independent data; the other fields are stable projections for
downstream clients. -/
structure Image (program : List PrimitiveInstruction) (bytes : List Byte) : Prop where
  exact : bytes = encode program
  length_eq : bytes.length = 4 * program.length
  instructionAt_eq : forall (i : Nat) (hi : i < program.length),
    instructionAt bytes (4 * i) =
      some (encodePrimitive (program.get ⟨i, hi⟩))

theorem image_encode (program : List PrimitiveInstruction) :
    Image program (encode program) :=
  { exact := rfl
    length_eq := encode_length program
    instructionAt_eq := instructionAt_encode_get program }

theorem Image.getElem?_eq {program : List PrimitiveInstruction}
    {bytes : List Byte} (h : Image program bytes) (i : Nat) :
    bytes[i]? = (encode program)[i]? := by
  rw [h.exact]

theorem Image.getByte {program : List PrimitiveInstruction}
    {bytes : List Byte} (h : Image program bytes) (i : Nat) :
    bytes[i]? = (encode program)[i]? :=
  h.getElem?_eq i

theorem Image.instructionAt {program : List PrimitiveInstruction}
    {bytes : List Byte} (h : Image program bytes)
    (i : Nat) (hi : i < program.length) :
    instructionAt bytes (4 * i) =
      some (encodePrimitive (program.get ⟨i, hi⟩)) :=
  h.instructionAt_eq i hi

end Program
end Encoding
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
