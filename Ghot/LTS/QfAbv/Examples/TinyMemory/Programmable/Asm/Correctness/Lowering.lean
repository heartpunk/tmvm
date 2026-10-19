import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Resolve
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Spec.Lowering

/-!
Soundness of label lookup, relocation, and pseudo lowering.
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

theorem lookupLabel_sound {labels : List (String × Nat)} {name : String}
    {target : Nat} (h : lookupLabel labels name = .ok target) :
    Spec.LabelLookupDenotes labels name target := by
  induction labels with
  | nil => simp [lookupLabel] at h
  | cons entry rest ih =>
      rcases entry with ⟨candidate, addr⟩
      by_cases heq : candidate = name
      · have htarget : addr = target := by
          simpa [lookupLabel, heq] using h
        subst target
        subst candidate
        exact .head
      · apply Spec.LabelLookupDenotes.tail heq
        apply ih
        simpa [lookupLabel, heq] using h

theorem lowerBranchOffset_sound {label : String} {pc target : Nat} {offset : Byte}
    (h : lowerBranchOffset label pc target = .ok offset) :
    Spec.BranchOffsetDenotes label pc target offset := by
  unfold lowerBranchOffset at h
  by_cases haligned : target % instructionBytes = 0
  · rw [if_pos haligned] at h
    by_cases hrange :
        (-128 : Int) <= Int.ofNat target - Int.ofNat pc /\
          Int.ofNat target - Int.ofNat pc <= 127
    · rw [if_pos hrange] at h
      have hresult :
          BitVec.ofInt byteWidth (Int.ofNat target - Int.ofNat pc) = offset := by
        simpa using h
      subst offset
      exact .intro haligned hrange.1 hrange.2
    · rw [if_neg hrange] at h
      simp at h
  · rw [if_neg haligned] at h
    simp at h

theorem lowerGotoOffset_sound {label : String} {pc target : Nat}
    {offset : BitVec 24} (h : lowerGotoOffset label pc target = .ok offset) :
    Spec.GotoOffsetDenotes label pc target offset := by
  unfold lowerGotoOffset at h
  by_cases haligned : target % instructionBytes = 0
  · rw [if_pos haligned] at h
    by_cases hrange :
        (-8388608 : Int) <= Int.ofNat target - Int.ofNat pc /\
          Int.ofNat target - Int.ofNat pc <= 8388607
    · rw [if_pos hrange] at h
      have hresult :
          BitVec.ofInt 24 (Int.ofNat target - Int.ofNat pc) = offset := by
        simpa using h
      subst offset
      exact .intro haligned hrange.1 hrange.2
    · rw [if_neg hrange] at h
      simp at h
  · rw [if_neg haligned] at h
    simp at h

theorem byte_signExtend_ofInt {delta : Int}
    (lower : (-128 : Int) <= delta) (upper : delta <= 127) :
    (BitVec.ofInt byteWidth delta).signExtend 32 = BitVec.ofInt 32 delta := by
  change (BitVec.ofInt 8 delta).signExtend 32 = BitVec.ofInt 32 delta
  simp only [BitVec.signExtend, BitVec.toInt_ofInt]
  congr 1
  apply Int.bmod_eq_of_le
  · simpa [show (2 ^ 8 : Nat) = 256 by decide] using lower
  · have hdelta : delta < 128 := by omega
    simpa [show (2 ^ 8 : Nat) = 256 by decide] using hdelta

theorem off24_signExtend_ofInt {delta : Int}
    (lower : (-8388608 : Int) <= delta) (upper : delta <= 8388607) :
    (BitVec.ofInt 24 delta).signExtend 32 = BitVec.ofInt 32 delta := by
  simp only [BitVec.signExtend, BitVec.toInt_ofInt]
  congr 1
  apply Int.bmod_eq_of_le
  · simpa [show (2 ^ 24 : Nat) = 16777216 by decide] using lower
  · have hdelta : delta < 8388608 := by omega
    simpa [show (2 ^ 24 : Nat) = 16777216 by decide] using hdelta

theorem relativeTarget_mod32 (pc target : Nat) :
    BitVec.ofNat 32 pc +
        BitVec.ofInt 32 (Int.ofNat target - Int.ofNat pc) =
      BitVec.ofNat 32 target := by
  change BitVec.ofInt 32 (Int.ofNat pc) +
      BitVec.ofInt 32 (Int.ofNat target - Int.ofNat pc) =
    BitVec.ofInt 32 (Int.ofNat target)
  rw [← BitVec.ofInt_add]
  congr 1
  omega

theorem branchOffset_target_mod32 {label : String} {pc target : Nat}
    {offset : Byte} (h : Spec.BranchOffsetDenotes label pc target offset) :
    BitVec.ofNat 32 pc + offset.signExtend 32 = BitVec.ofNat 32 target := by
  cases h with
  | intro aligned lower upper =>
      rw [byte_signExtend_ofInt lower upper]
      exact relativeTarget_mod32 pc target

theorem gotoOffset_target_mod32 {label : String} {pc target : Nat}
    {offset : BitVec 24} (h : Spec.GotoOffsetDenotes label pc target offset) :
    BitVec.ofNat 32 pc + offset.signExtend 32 = BitVec.ofNat 32 target := by
  cases h with
  | intro aligned lower upper =>
      rw [off24_signExtend_ofInt lower upper]
      exact relativeTarget_mod32 pc target

theorem branchOffset_target_exact_of_noWrap {label : String} {pc target : Nat}
    {offset : Byte} (h : Spec.BranchOffsetDenotes label pc target offset)
    (hnoWrap : Spec.RelocationNoWrap pc target) :
    (BitVec.ofNat 32 pc + offset.signExtend 32).toNat = target := by
  rw [branchOffset_target_mod32 h, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hnoWrap.2

theorem gotoOffset_target_exact_of_noWrap {label : String} {pc target : Nat}
    {offset : BitVec 24} (h : Spec.GotoOffsetDenotes label pc target offset)
    (hnoWrap : Spec.RelocationNoWrap pc target) :
    (BitVec.ofNat 32 pc + offset.signExtend 32).toNat = target := by
  rw [gotoOffset_target_mod32 h, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hnoWrap.2

theorem parsedToPrimitive_sound {labels : List (String × Nat)} {pc : Nat}
    {parsed : ParsedInstruction} {primitive : PrimitiveInstruction}
    (h : parsedToPrimitive labels pc parsed = .ok primitive) :
    Spec.ParsedToPrimitiveDenotes labels pc parsed primitive := by
  cases parsed with
  | halt =>
      have hresult : PrimitiveInstruction.halt = primitive := by
        simpa [parsedToPrimitive] using h
      subst primitive
      exact .halt
  | addi rd rs1 imm8 =>
      have hresult : PrimitiveInstruction.addi rd rs1 imm8 = primitive := by
        simpa [parsedToPrimitive] using h
      subst primitive
      exact .addi rd rs1 imm8
  | add rd rs1 rs2 =>
      have hresult : PrimitiveInstruction.add rd rs1 rs2 = primitive := by
        simpa [parsedToPrimitive] using h
      subst primitive
      exact .add rd rs1 rs2
  | lb rd rs1 off8 =>
      have hresult : PrimitiveInstruction.lb rd rs1 off8 = primitive := by
        simpa [parsedToPrimitive] using h
      subst primitive
      exact .lb rd rs1 off8
  | sb rs2 rs1 off8 =>
      have hresult : PrimitiveInstruction.sb rs2 rs1 off8 = primitive := by
        simpa [parsedToPrimitive] using h
      subst primitive
      exact .sb rs2 rs1 off8
  | beq rs1 rs2 target =>
      cases target with
      | raw off8 =>
          have hresult : PrimitiveInstruction.beq rs1 rs2 off8 = primitive := by
            simpa [parsedToPrimitive] using h
          subst primitive
          exact .beq .raw
      | label name =>
          cases hlookup : lookupLabel labels name with
          | error err => simp [parsedToPrimitive, Bind.bind, Except.bind, hlookup] at h
          | ok target =>
              cases hoffset : lowerBranchOffset name pc target with
              | error err =>
                  simp [parsedToPrimitive, Bind.bind, Except.bind, hlookup, hoffset] at h
              | ok off8 =>
                  have hresult : PrimitiveInstruction.beq rs1 rs2 off8 = primitive := by
                    simpa [parsedToPrimitive, Bind.bind, Except.bind, hlookup, hoffset]
                      using h
                  subst primitive
                  exact .beq (.label (lookupLabel_sound hlookup)
                    (lowerBranchOffset_sound hoffset))
  | goto target =>
      cases target with
      | raw off24 =>
          have hresult : PrimitiveInstruction.goto off24 = primitive := by
            simpa [parsedToPrimitive] using h
          subst primitive
          exact .goto .raw
      | label name =>
          cases hlookup : lookupLabel labels name with
          | error err => simp [parsedToPrimitive, Bind.bind, Except.bind, hlookup] at h
          | ok target =>
              cases hoffset : lowerGotoOffset name pc target with
              | error err =>
                  simp [parsedToPrimitive, Bind.bind, Except.bind, hlookup, hoffset] at h
              | ok off24 =>
                  have hresult : PrimitiveInstruction.goto off24 = primitive := by
                    simpa [parsedToPrimitive, Bind.bind, Except.bind, hlookup, hoffset]
                      using h
                  subst primitive
                  exact .goto (.label (lookupLabel_sound hlookup)
                    (lowerGotoOffset_sound hoffset))
  | slli rd rs1 shamt8 =>
      have hresult : PrimitiveInstruction.slli rd rs1 shamt8 = primitive := by
        simpa [parsedToPrimitive] using h
      subst primitive
      exact .slli rd rs1 shamt8
  | srli rd rs1 shamt8 =>
      have hresult : PrimitiveInstruction.srli rd rs1 shamt8 = primitive := by
        simpa [parsedToPrimitive] using h
      subst primitive
      exact .srli rd rs1 shamt8
  | srai rd rs1 shamt8 =>
      have hresult : PrimitiveInstruction.srai rd rs1 shamt8 = primitive := by
        simpa [parsedToPrimitive] using h
      subst primitive
      exact .srai rd rs1 shamt8
  | mul rd rs1 rs2 =>
      have hresult : PrimitiveInstruction.mul rd rs1 rs2 = primitive := by
        simpa [parsedToPrimitive] using h
      subst primitive
      exact .mul rd rs1 rs2
  | li rd imm8 =>
      have hresult : PrimitiveInstruction.addi rd x0 imm8 = primitive := by
        simpa [parsedToPrimitive] using h
      subst primitive
      exact .li rd imm8
  | mov rd rs =>
      have hresult : PrimitiveInstruction.addi rd rs 0#8 = primitive := by
        simpa [parsedToPrimitive] using h
      subst primitive
      exact .mov rd rs
  | beqz rs target =>
      cases target with
      | raw off8 =>
          have hresult : PrimitiveInstruction.beq rs x0 off8 = primitive := by
            simpa [parsedToPrimitive] using h
          subst primitive
          exact .beqz .raw
      | label name =>
          cases hlookup : lookupLabel labels name with
          | error err => simp [parsedToPrimitive, Bind.bind, Except.bind, hlookup] at h
          | ok target =>
              cases hoffset : lowerBranchOffset name pc target with
              | error err =>
                  simp [parsedToPrimitive, Bind.bind, Except.bind, hlookup, hoffset] at h
              | ok off8 =>
                  have hresult : PrimitiveInstruction.beq rs x0 off8 = primitive := by
                    simpa [parsedToPrimitive, Bind.bind, Except.bind, hlookup, hoffset]
                      using h
                  subst primitive
                  exact .beqz (.label (lookupLabel_sound hlookup)
                    (lowerBranchOffset_sound hoffset))
  | jmp target =>
      cases target with
      | raw off8 =>
          have hresult : PrimitiveInstruction.beq x0 x0 off8 = primitive := by
            simpa [parsedToPrimitive] using h
          subst primitive
          exact .jmp .raw
      | label name =>
          cases hlookup : lookupLabel labels name with
          | error err => simp [parsedToPrimitive, Bind.bind, Except.bind, hlookup] at h
          | ok target =>
              cases hoffset : lowerBranchOffset name pc target with
              | error err =>
                  simp [parsedToPrimitive, Bind.bind, Except.bind, hlookup, hoffset] at h
              | ok off8 =>
                  have hresult : PrimitiveInstruction.beq x0 x0 off8 = primitive := by
                    simpa [parsedToPrimitive, Bind.bind, Except.bind, hlookup, hoffset]
                      using h
                  subst primitive
                  exact .jmp (.label (lookupLabel_sound hlookup)
                    (lowerBranchOffset_sound hoffset))

theorem resolveInstructions_sound {labels : List (String × Nat)}
    {located : List (Nat × ParsedInstruction)}
    {program : List PrimitiveInstruction}
    (h : resolveInstructions labels located = .ok program) :
    Spec.LocatedProgramLowers labels located program := by
  induction located generalizing program with
  | nil =>
      have hresult : ([] : List PrimitiveInstruction) = program := by
        simpa [resolveInstructions] using h
      subst program
      exact .nil
  | cons entry rest ih =>
      rcases entry with ⟨pc, parsed⟩
      cases hprimitive : parsedToPrimitive labels pc parsed with
      | error err =>
          simp [resolveInstructions, Bind.bind, Except.bind, hprimitive] at h
      | ok primitive =>
          cases htail : resolveInstructions labels rest with
          | error err =>
              simp [resolveInstructions, Bind.bind, Except.bind, hprimitive, htail] at h
          | ok tailProgram =>
              have hresult : primitive :: tailProgram = program := by
                simpa [resolveInstructions, Bind.bind, Except.bind, hprimitive, htail]
                  using h
              subst program
              exact .cons (parsedToPrimitive_sound hprimitive) (ih htail)

theorem locatedProgramLowers_length {labels : List (String × Nat)}
    {located : List (Nat × ParsedInstruction)} {program : List PrimitiveInstruction}
    (h : Spec.LocatedProgramLowers labels located program) :
    located.length = program.length := by
  induction h with
  | nil => rfl
  | cons head tail ih => simp [ih]

end Correctness
end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
