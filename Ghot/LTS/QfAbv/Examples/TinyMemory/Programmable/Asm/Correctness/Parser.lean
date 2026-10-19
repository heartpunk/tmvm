import Init.Data.String.Lemmas.IsEmpty
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Parser
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Spec.Instruction
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Correctness.ParseFields

/-!
Soundness of mnemonic and operand splitting for the programmable TinyMemory
assembler. Instruction dispatch soundness is built on these lemmas below.
-/

namespace Ghot
namespace LTS
namespace QfAbv
namespace Examples
namespace TinyMemory
namespace Programmable
namespace Asm
namespace Correctness

theorem isAsciiWhitespace_iff {c : Char} :
    isAsciiWhitespace c = true <-> Spec.AsciiWhitespace c := by
  simp [isAsciiWhitespace, Spec.AsciiWhitespace, Bool.or_eq_true, or_assoc]

private theorem splitMnemonicGo_sound (acc chars : List Char)
    (hacc : forall c, c ∈ acc -> Not (Spec.AsciiWhitespace c)) :
    Spec.MnemonicSplitDenotes
      (String.ofList (acc.reverse ++ chars))
      (splitMnemonic.go acc chars).1
      (splitMnemonic.go acc chars).2 := by
  induction chars generalizing acc with
  | nil =>
      cases acc with
      | nil =>
          simpa [splitMnemonic.go.eq_1] using Spec.MnemonicSplitDenotes.empty
      | cons head tail =>
          have hplain : forall c, c ∈ (head :: tail).reverse ->
              Not (Spec.AsciiWhitespace c) := by
            intro c hc
            exact hacc c (List.mem_reverse.mp hc)
          have hterminal := Spec.MnemonicSplitDenotes.terminal
            (chars := (head :: tail).reverse) (by simp) hplain
          simpa [splitMnemonic.go.eq_1] using hterminal
  | cons c rest ih =>
      by_cases hspace : isAsciiWhitespace c = true
      · have hspaceSpec : Spec.AsciiWhitespace c := isAsciiWhitespace_iff.mp hspace
        cases acc with
        | nil =>
            have hleading := Spec.MnemonicSplitDenotes.leading
              (separator := c) (suffix := rest) hspaceSpec
            simpa [splitMnemonic.go.eq_2, hspace, trimAsciiString] using hleading
        | cons head tail =>
            have hplain : forall x, x ∈ (head :: tail).reverse ->
                Not (Spec.AsciiWhitespace x) := by
              intro x hx
              exact hacc x (List.mem_reverse.mp hx)
            have hseparated := Spec.MnemonicSplitDenotes.separated
              (prefixChars := (head :: tail).reverse)
              (separator := c) (suffix := rest) (by simp) hplain hspaceSpec
            simpa [splitMnemonic.go.eq_2, hspace, trimAsciiString] using hseparated
      · have hnotSpace : Not (Spec.AsciiWhitespace c) := by
          intro hc
          exact hspace (isAsciiWhitespace_iff.mpr hc)
        have hacc' : forall x, x ∈ c :: acc -> Not (Spec.AsciiWhitespace x) := by
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hnotSpace
          · exact hacc x hx
        have hrecursive := ih (c :: acc) hacc'
        simpa [splitMnemonic.go.eq_2, hspace, List.reverse_cons,
          List.append_assoc] using hrecursive

theorem splitMnemonic_sound (source : String) :
    Spec.MnemonicSplitDenotes source
      (splitMnemonic source).1 (splitMnemonic source).2 := by
  have h := splitMnemonicGo_sound [] source.toList (by simp)
  simpa [splitMnemonic] using h

private theorem listDenotes_trim (raw : List String) :
    Spec.ListDenotes
      (fun source target => target = source.trimAscii.toString)
      raw (raw.map trimAsciiString) := by
  induction raw with
  | nil => exact .nil
  | cons source rest ih =>
      exact .cons rfl ih

theorem splitOperands_sound (rest : String) :
    Spec.ListDenotes
      (fun source target => target = source.trimAscii.toString)
      (splitOnChar rest ',') (splitOperands rest) := by
  unfold splitOperands
  exact listDenotes_trim (splitOnChar rest ',')

theorem operandSplit_sound (rest : String) :
    Spec.OperandSplitDenotes rest
      (if rest.isEmpty = true then [] else splitOperands rest) := by
  by_cases hempty : rest.isEmpty = true
  · have hrest : rest = "" := String.isEmpty_iff.mp hempty
    subst rest
    simpa using Spec.OperandSplitDenotes.empty
  · have hneProp : rest ≠ "" := by
      intro hrest
      subst rest
      simp at hempty
    have hne : (rest != "") = true := by
      simpa using hneProp
    have hspec := Spec.OperandSplitDenotes.nonempty
      (rest := rest) (raw := splitOnChar rest ',') (operands := splitOperands rest)
      hne rfl (splitOperands_sound rest)
    simpa [hempty] using hspec

theorem parseInstructionText_sound {text : String} {instr : ParsedInstruction}
    (h : parseInstructionText text = .ok instr) :
    Spec.InstructionTextDenotes text instr := by
  unfold parseInstructionText at h
  simp only at h
  generalize hsplit : splitMnemonic (trimAsciiString text) = split at h
  rcases split with ⟨mnemonic, rest⟩
  simp only at h
  generalize hoperands :
    (if rest.isEmpty = true then [] else splitOperands rest) = operands at h
  have hmnemonic :
      Spec.MnemonicSplitDenotes (trimAsciiString text) mnemonic rest := by
    simpa [hsplit] using splitMnemonic_sound (trimAsciiString text)
  have hopSplit : Spec.OperandSplitDenotes rest operands := by
    simpa only [hoperands] using operandSplit_sound rest
  refine Spec.InstructionTextDenotes.intro rfl hmnemonic hopSplit ?_
  split at h
  · split at h
    · have hresult : ParsedInstruction.halt = instr := by simpa using h
      subst instr
      exact Spec.InstructionOperandsDenote.halt
    · simp at h
  · split at h
    · rename_i oldMnemonic oldOperands rdText rs1Text immText
      cases hrd : parseReg rdText with
      | error err => simp [Bind.bind, Except.bind, hrd] at h
      | ok rd =>
          cases hrs1 : parseReg rs1Text with
          | error err => simp [Bind.bind, Except.bind, hrd, hrs1] at h
          | ok rs1 =>
              cases himm : parseSignedByteField immText with
              | error err => simp [Bind.bind, Except.bind, hrd, hrs1, himm] at h
              | ok imm8 =>
                  have hresult : ParsedInstruction.addi rd rs1 imm8 = instr := by
                    simpa [Bind.bind, Except.bind, hrd, hrs1, himm] using h
                  subst instr
                  exact Spec.InstructionOperandsDenote.addi
                    (parseReg_sound hrd) (parseReg_sound hrs1)
                    (parseSignedByteField_sound himm)
    · simp at h
  · split at h
    · rename_i oldMnemonic oldOperands rdText rs1Text rs2Text
      cases hrd : parseReg rdText with
      | error err => simp [Bind.bind, Except.bind, hrd] at h
      | ok rd =>
          cases hrs1 : parseReg rs1Text with
          | error err => simp [Bind.bind, Except.bind, hrd, hrs1] at h
          | ok rs1 =>
              cases hrs2 : parseReg rs2Text with
              | error err => simp [Bind.bind, Except.bind, hrd, hrs1, hrs2] at h
              | ok rs2 =>
                  have hresult : ParsedInstruction.add rd rs1 rs2 = instr := by
                    simpa [Bind.bind, Except.bind, hrd, hrs1, hrs2] using h
                  subst instr
                  exact Spec.InstructionOperandsDenote.add
                    (parseReg_sound hrd) (parseReg_sound hrs1) (parseReg_sound hrs2)
    · simp at h
  · split at h
    · rename_i oldMnemonic oldOperands rdText memText
      cases hrd : parseReg rdText with
      | error err => simp [Bind.bind, Except.bind, hrd] at h
      | ok rd =>
          cases hmem : parseMemOperand memText with
          | error err => simp [Bind.bind, Except.bind, hrd, hmem] at h
          | ok parsedMem =>
              rcases parsedMem with ⟨off8, rs1⟩
              have hresult : ParsedInstruction.lb rd rs1 off8 = instr := by
                simpa [Bind.bind, Except.bind, hrd, hmem] using h
              subst instr
              exact Spec.InstructionOperandsDenote.lb
                (parseReg_sound hrd) (parseMemOperand_sound hmem)
    · simp at h
  · split at h
    · rename_i oldMnemonic oldOperands rs2Text memText
      cases hrs2 : parseReg rs2Text with
      | error err => simp [Bind.bind, Except.bind, hrs2] at h
      | ok rs2 =>
          cases hmem : parseMemOperand memText with
          | error err => simp [Bind.bind, Except.bind, hrs2, hmem] at h
          | ok parsedMem =>
              rcases parsedMem with ⟨off8, rs1⟩
              have hresult : ParsedInstruction.sb rs2 rs1 off8 = instr := by
                simpa [Bind.bind, Except.bind, hrs2, hmem] using h
              subst instr
              exact Spec.InstructionOperandsDenote.sb
                (parseReg_sound hrs2) (parseMemOperand_sound hmem)
    · simp at h
  · split at h
    · rename_i oldMnemonic oldOperands rs1Text rs2Text targetText
      cases hrs1 : parseReg rs1Text with
      | error err => simp [Bind.bind, Except.bind, hrs1] at h
      | ok rs1 =>
          cases hrs2 : parseReg rs2Text with
          | error err => simp [Bind.bind, Except.bind, hrs1, hrs2] at h
          | ok rs2 =>
              cases htarget : parseBranchOperand targetText with
              | error err => simp [Bind.bind, Except.bind, hrs1, hrs2, htarget] at h
              | ok target =>
                  have hresult : ParsedInstruction.beq rs1 rs2 target = instr := by
                    simpa [Bind.bind, Except.bind, hrs1, hrs2, htarget] using h
                  subst instr
                  exact Spec.InstructionOperandsDenote.beq
                    (parseReg_sound hrs1) (parseReg_sound hrs2)
                    (parseBranchOperand_sound htarget)
    · simp at h
  · split at h
    · rename_i oldMnemonic oldOperands targetText
      cases htarget : parseGotoOperand targetText with
      | error err => simp [Bind.bind, Except.bind, htarget] at h
      | ok target =>
          have hresult : ParsedInstruction.goto target = instr := by
            simpa [Bind.bind, Except.bind, htarget] using h
          subst instr
          exact Spec.InstructionOperandsDenote.goto
            (parseGotoOperand_sound htarget)
    · simp at h
  · split at h
    · rename_i oldMnemonic oldOperands rdText rs1Text shamtText
      cases hrd : parseReg rdText with
      | error err => simp [Bind.bind, Except.bind, hrd] at h
      | ok rd =>
          cases hrs1 : parseReg rs1Text with
          | error err => simp [Bind.bind, Except.bind, hrd, hrs1] at h
          | ok rs1 =>
              cases hshamt : parseRawByteField shamtText with
              | error err => simp [Bind.bind, Except.bind, hrd, hrs1, hshamt] at h
              | ok shamt8 =>
                  have hresult : ParsedInstruction.slli rd rs1 shamt8 = instr := by
                    simpa [Bind.bind, Except.bind, hrd, hrs1, hshamt] using h
                  subst instr
                  exact Spec.InstructionOperandsDenote.slli
                    (parseReg_sound hrd) (parseReg_sound hrs1)
                    (parseRawByteField_sound hshamt)
    · simp at h
  · split at h
    · rename_i oldMnemonic oldOperands rdText rs1Text shamtText
      cases hrd : parseReg rdText with
      | error err => simp [Bind.bind, Except.bind, hrd] at h
      | ok rd =>
          cases hrs1 : parseReg rs1Text with
          | error err => simp [Bind.bind, Except.bind, hrd, hrs1] at h
          | ok rs1 =>
              cases hshamt : parseRawByteField shamtText with
              | error err => simp [Bind.bind, Except.bind, hrd, hrs1, hshamt] at h
              | ok shamt8 =>
                  have hresult : ParsedInstruction.srli rd rs1 shamt8 = instr := by
                    simpa [Bind.bind, Except.bind, hrd, hrs1, hshamt] using h
                  subst instr
                  exact Spec.InstructionOperandsDenote.srli
                    (parseReg_sound hrd) (parseReg_sound hrs1)
                    (parseRawByteField_sound hshamt)
    · simp at h
  · split at h
    · rename_i oldMnemonic oldOperands rdText rs1Text shamtText
      cases hrd : parseReg rdText with
      | error err => simp [Bind.bind, Except.bind, hrd] at h
      | ok rd =>
          cases hrs1 : parseReg rs1Text with
          | error err => simp [Bind.bind, Except.bind, hrd, hrs1] at h
          | ok rs1 =>
              cases hshamt : parseRawByteField shamtText with
              | error err => simp [Bind.bind, Except.bind, hrd, hrs1, hshamt] at h
              | ok shamt8 =>
                  have hresult : ParsedInstruction.srai rd rs1 shamt8 = instr := by
                    simpa [Bind.bind, Except.bind, hrd, hrs1, hshamt] using h
                  subst instr
                  exact Spec.InstructionOperandsDenote.srai
                    (parseReg_sound hrd) (parseReg_sound hrs1)
                    (parseRawByteField_sound hshamt)
    · simp at h
  · split at h
    · rename_i oldMnemonic oldOperands rdText rs1Text rs2Text
      cases hrd : parseReg rdText with
      | error err => simp [Bind.bind, Except.bind, hrd] at h
      | ok rd =>
          cases hrs1 : parseReg rs1Text with
          | error err => simp [Bind.bind, Except.bind, hrd, hrs1] at h
          | ok rs1 =>
              cases hrs2 : parseReg rs2Text with
              | error err => simp [Bind.bind, Except.bind, hrd, hrs1, hrs2] at h
              | ok rs2 =>
                  have hresult : ParsedInstruction.mul rd rs1 rs2 = instr := by
                    simpa [Bind.bind, Except.bind, hrd, hrs1, hrs2] using h
                  subst instr
                  exact Spec.InstructionOperandsDenote.mul
                    (parseReg_sound hrd) (parseReg_sound hrs1) (parseReg_sound hrs2)
    · simp at h
  · split at h
    · rename_i oldMnemonic oldOperands rdText immText
      cases hrd : parseReg rdText with
      | error err => simp [Bind.bind, Except.bind, hrd] at h
      | ok rd =>
          cases himm : parseSignedByteField immText with
          | error err => simp [Bind.bind, Except.bind, hrd, himm] at h
          | ok imm8 =>
              have hresult : ParsedInstruction.li rd imm8 = instr := by
                simpa [Bind.bind, Except.bind, hrd, himm] using h
              subst instr
              exact Spec.InstructionOperandsDenote.li
                (parseReg_sound hrd) (parseSignedByteField_sound himm)
    · simp at h
  · split at h
    · rename_i oldMnemonic oldOperands rdText rsText
      cases hrd : parseReg rdText with
      | error err => simp [Bind.bind, Except.bind, hrd] at h
      | ok rd =>
          cases hrs : parseReg rsText with
          | error err => simp [Bind.bind, Except.bind, hrd, hrs] at h
          | ok rs =>
              have hresult : ParsedInstruction.mov rd rs = instr := by
                simpa [Bind.bind, Except.bind, hrd, hrs] using h
              subst instr
              exact Spec.InstructionOperandsDenote.mov
                (parseReg_sound hrd) (parseReg_sound hrs)
    · simp at h
  · split at h
    · rename_i oldMnemonic oldOperands rsText targetText
      cases hrs : parseReg rsText with
      | error err => simp [Bind.bind, Except.bind, hrs] at h
      | ok rs =>
          cases htarget : parseBranchOperand targetText with
          | error err => simp [Bind.bind, Except.bind, hrs, htarget] at h
          | ok target =>
              have hresult : ParsedInstruction.beqz rs target = instr := by
                simpa [Bind.bind, Except.bind, hrs, htarget] using h
              subst instr
              exact Spec.InstructionOperandsDenote.beqz
                (parseReg_sound hrs) (parseBranchOperand_sound htarget)
    · simp at h
  · split at h
    · rename_i oldMnemonic oldOperands targetText
      cases htarget : parseBranchOperand targetText with
      | error err => simp [Bind.bind, Except.bind, htarget] at h
      | ok target =>
          have hresult : ParsedInstruction.jmp target = instr := by
            simpa [Bind.bind, Except.bind, htarget] using h
          subst instr
          exact Spec.InstructionOperandsDenote.jmp
            (parseBranchOperand_sound htarget)
    · simp at h
  · simp at h

end Correctness
end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
