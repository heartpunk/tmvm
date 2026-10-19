import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.ParseFields
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Spec.Tokens

/-!
Soundness of the executable TinyMemory assembler field parsers with respect to
the independent token relations in `Asm.Spec.Tokens`.
-/

namespace Ghot
namespace LTS
namespace QfAbv
namespace Examples
namespace TinyMemory
namespace Programmable
namespace Asm
namespace Correctness

theorem digitVal?_sound {c : Char} {digit : Nat}
    (h : digitVal? c = some digit) :
    Spec.HexDigitDenotes c digit := by
  unfold digitVal? at h
  simp only at h
  split at h
  · rename_i hdec
    have hrange : 48 <= c.toNat /\ c.toNat <= 57 := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hdec
    simp only [Option.some.injEq] at h
    subst digit
    exact Or.inl <| ⟨hrange.1, hrange.2, rfl⟩
  · split at h
    · rename_i hdec
      have hrange : 65 <= c.toNat /\ c.toNat <= 70 := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using hdec
      simp only [Option.some.injEq] at h
      subst digit
      exact Or.inr <| Or.inl <| ⟨hrange.1, hrange.2, rfl⟩
    · split at h
      · rename_i hdec
        have hrange : 97 <= c.toNat /\ c.toNat <= 102 := by
          simpa only [Bool.and_eq_true, decide_eq_true_eq] using hdec
        simp only [Option.some.injEq] at h
        subst digit
        exact Or.inr <| Or.inr <| ⟨hrange.1, hrange.2, rfl⟩
      · simp at h

theorem parseDigitsAcc_sound {base acc value : Nat} {chars : List Char}
    (h : parseDigitsAcc base chars acc = some value) :
    Spec.DigitsAccDenote base chars acc value := by
  induction chars generalizing acc with
  | nil =>
      simp [parseDigitsAcc] at h
      subst value
      exact .nil acc
  | cons c rest ih =>
      cases hdigit : digitVal? c with
      | none => simp [parseDigitsAcc, hdigit] at h
      | some digit =>
          by_cases hbase : digit < base
          · have hrest :
                parseDigitsAcc base rest (acc * base + digit) = some value := by
              simpa [parseDigitsAcc, hdigit, hbase] using h
            exact .cons ⟨digitVal?_sound hdigit, hbase⟩ (ih hrest)
          · simp [parseDigitsAcc, hdigit, hbase] at h

theorem parseDigits_sound {base value : Nat} {chars : List Char}
    (h : parseDigits base chars = some value) :
    Spec.DigitsDenote base chars value := by
  cases chars with
  | nil => simp [parseDigits] at h
  | cons c rest =>
      refine ⟨by simp, parseDigitsAcc_sound ?_⟩
      simpa [parseDigits] using h

theorem parseDecimalNat?_sound {token : String} {value : Nat}
    (h : parseDecimalNat? token = some value) :
    Spec.DigitsDenote 10 token.toList value := by
  exact parseDigits_sound (by simpa [parseDecimalNat?] using h)

theorem parseHexNat?_sound {token : String} {value : Nat}
    (h : parseHexNat? token = some value) :
    Spec.HexTokenDenotes token value := by
  by_cases hlower : token.startsWith "0x" = true
  · apply Spec.HexTokenDenotes.lower hlower
    apply parseDigits_sound
    simpa [parseHexNat?, hlower] using h
  · by_cases hupper : token.startsWith "0X" = true
    · apply Spec.HexTokenDenotes.upper (by simpa using hlower) hupper
      apply parseDigits_sound
      simpa [parseHexNat?, hlower, hupper] using h
    · simp [parseHexNat?, hlower, hupper] at h

theorem parseSignedDecimal?_sound {token : String} {value : Int}
    (h : parseSignedDecimal? token = some value) :
    Spec.SignedDecimalTokenDenotes token value := by
  unfold parseSignedDecimal? at h
  split at h
  · rename_i hnegative
    cases hdigits : parseDecimalNat? (token.drop 1).copy with
    | none => simp [hdigits] at h
    | some magnitude =>
        have hvalue : -Int.ofNat magnitude = value := by
          simpa [hdigits] using h
        subst value
        exact Spec.SignedDecimalTokenDenotes.negative hnegative
          (parseDecimalNat?_sound hdigits)
  · rename_i hnegative
    cases hdigits : parseDecimalNat? token with
    | none => simp [hdigits] at h
    | some magnitude =>
        have hvalue : Int.ofNat magnitude = value := by
          simpa [hdigits] using h
        subst value
        exact Spec.SignedDecimalTokenDenotes.nonnegative (by simpa using hnegative)
          (parseDecimalNat?_sound hdigits)

theorem parseSignedDecimalWithPlus?_sound {token : String} {value : Int}
    (h : parseSignedDecimalWithPlus? token = some value) :
    Spec.IntegerTokenDenotes token value := by
  unfold parseSignedDecimalWithPlus? at h
  split at h
  · rename_i hpositive
    cases hdigits : parseDecimalNat? (token.drop 1).copy with
    | none => simp [hdigits] at h
    | some magnitude =>
        have hvalue : Int.ofNat magnitude = value := by
          simpa [hdigits] using h
        subst value
        exact Spec.IntegerTokenDenotes.positive hpositive
          (parseDecimalNat?_sound hdigits)
  · rename_i hpositive
    apply Spec.IntegerTokenDenotes.plain (by simpa using hpositive)
    apply parseSignedDecimal?_sound
    exact h

theorem parseSignedByteField_sound {source : String} {value : Byte}
    (h : parseSignedByteField source = .ok value) :
    Spec.SignedByteTokenDenotes (Spec.normalizeToken source) value := by
  change Spec.SignedByteTokenDenotes (trimAsciiString source) value
  unfold parseSignedByteField at h
  by_cases hhex :
      ((trimAsciiString source).startsWith "0x" ||
        (trimAsciiString source).startsWith "0X") = true
  · cases hparsed : parseHexNat? (trimAsciiString source) with
    | none => simp [hhex, hparsed] at h
    | some parsed =>
        by_cases hrange : parsed <= 255
        · have hvalue : BitVec.ofNat byteWidth parsed = value := by
            simpa [hhex, hparsed, hrange] using h
          subst value
          exact .hex (parseHexNat?_sound hparsed) hrange
        · simp [hhex, hparsed, hrange] at h
  · cases hparsed : parseSignedDecimal? (trimAsciiString source) with
    | none => simp [hhex, hparsed] at h
    | some parsed =>
        by_cases hrange : -128 <= parsed /\ parsed <= 127
        · have hvalue : BitVec.ofInt byteWidth parsed = value := by
            simpa [hhex, hparsed, hrange] using h
          subst value
          exact .decimal (parseSignedDecimal?_sound hparsed) hrange.1 hrange.2
        · simp [hhex, hparsed, hrange] at h

theorem parseRawByteField_sound {source : String} {value : Byte}
    (h : parseRawByteField source = .ok value) :
    Spec.RawByteTokenDenotes (Spec.normalizeToken source) value := by
  change Spec.RawByteTokenDenotes (trimAsciiString source) value
  unfold parseRawByteField at h
  by_cases hhex :
      ((trimAsciiString source).startsWith "0x" ||
        (trimAsciiString source).startsWith "0X") = true
  · cases hparsed : parseHexNat? (trimAsciiString source) with
    | none => simp [hhex, hparsed] at h
    | some parsed =>
        by_cases hrange : parsed <= 255
        · have hvalue : BitVec.ofNat byteWidth parsed = value := by
            simpa [hhex, hparsed, hrange] using h
          subst value
          exact .hex (parseHexNat?_sound hparsed) hrange
        · simp [hhex, hparsed, hrange] at h
  · cases hparsed : parseSignedDecimalWithPlus? (trimAsciiString source) with
    | none => simp [hhex, hparsed] at h
    | some parsed =>
        by_cases hrange : 0 <= parsed /\ parsed <= 255
        · have hvalue : BitVec.ofInt byteWidth parsed = value := by
            simpa [hhex, hparsed, hrange] using h
          subst value
          exact .decimal (parseSignedDecimalWithPlus?_sound hparsed) hrange.1 hrange.2
        · simp [hhex, hparsed, hrange] at h

theorem parseSigned24Field_sound {source : String} {value : BitVec 24}
    (h : parseSigned24Field source = .ok value) :
    Spec.Off24TokenDenotes (Spec.normalizeToken source) value := by
  change Spec.Off24TokenDenotes (trimAsciiString source) value
  unfold parseSigned24Field at h
  by_cases hhex :
      ((trimAsciiString source).startsWith "0x" ||
        (trimAsciiString source).startsWith "0X") = true
  · cases hparsed : parseHexNat? (trimAsciiString source) with
    | none => simp [hhex, hparsed] at h
    | some parsed =>
        by_cases hrange : parsed <= 16777215
        · have hvalue : BitVec.ofNat 24 parsed = value := by
            simpa [hhex, hparsed, hrange] using h
          subst value
          exact .hex (parseHexNat?_sound hparsed) hrange
        · simp [hhex, hparsed, hrange] at h
  · cases hparsed : parseSignedDecimalWithPlus? (trimAsciiString source) with
    | none => simp [hhex, hparsed] at h
    | some parsed =>
        by_cases hrange : -8388608 <= parsed /\ parsed <= 8388607
        · have hvalue : BitVec.ofInt 24 parsed = value := by
            simpa [hhex, hparsed, hrange] using h
          subst value
          exact .decimal (parseSignedDecimalWithPlus?_sound hparsed) hrange.1 hrange.2
        · simp [hhex, hparsed, hrange] at h

theorem parseReg_sound {source : String} {reg : RegIndex}
    (h : parseReg source = .ok reg) :
    Spec.RegisterTokenDenotes (Spec.normalizeToken source) reg := by
  change Spec.RegisterTokenDenotes (trimAsciiString source) reg
  unfold parseReg at h
  split at h <;> simp_all
  all_goals subst reg
  all_goals first
    | exact Spec.RegisterTokenDenotes.x0
    | exact Spec.RegisterTokenDenotes.x1
    | exact Spec.RegisterTokenDenotes.x2
    | exact Spec.RegisterTokenDenotes.x3
    | exact Spec.RegisterTokenDenotes.x4
    | exact Spec.RegisterTokenDenotes.x5
    | exact Spec.RegisterTokenDenotes.x6
    | exact Spec.RegisterTokenDenotes.x7

theorem isLabelStart_sound {c : Char} (h : isLabelStart c = true) :
    Spec.LabelStartDenotes c := by
  simpa [isLabelStart, Spec.LabelStartDenotes, Bool.and_eq_true, Bool.or_eq_true,
    or_assoc]
    using h

theorem isLabelRest_sound {c : Char} (h : isLabelRest c = true) :
    Spec.LabelRestDenotes c := by
  simpa [isLabelRest, isDigit, isLabelStart, Spec.LabelRestDenotes,
    Spec.LabelStartDenotes, Bool.and_eq_true, Bool.or_eq_true, or_assoc] using h

theorem validLabelName_sound {token : String} (h : validLabelName token = true) :
    Spec.LabelTokenDenotes token token := by
  unfold validLabelName at h
  cases hchars : token.toList with
  | nil => simp [hchars] at h
  | cons head rest =>
      have hparts : isLabelStart head = true /\ rest.all isLabelRest = true := by
        simpa [hchars, Bool.and_eq_true] using h
      refine .intro rfl hchars (isLabelStart_sound hparts.1) ?_
      intro c hc
      exact isLabelRest_sound ((List.all_eq_true.mp hparts.2) c hc)

theorem parseMemOperand_sound {source : String} {offset : Byte} {base : RegIndex}
    (h : parseMemOperand source = .ok (offset, base)) :
    Spec.MemoryTokenDenotes (Spec.normalizeToken source) base offset := by
  change Spec.MemoryTokenDenotes (trimAsciiString source) base offset
  unfold parseMemOperand at h
  simp only at h
  generalize hparts : splitOnChar (trimAsciiString source) '(' = parts at h
  cases parts with
  | nil => simp at h
  | cons offsetText tail =>
      cases tail with
      | nil => simp at h
      | cons baseWithClose extra =>
          cases extra with
          | cons third more => simp at h
          | nil =>
              simp only at h
              by_cases hclose : baseWithClose.endsWith ")" = true
              · rw [if_pos hclose] at h
                by_cases htrim :
                    (decide (offsetText = trimAsciiString offsetText) &&
                      decide ((baseWithClose.dropEnd 1).toString =
                        trimAsciiString (baseWithClose.dropEnd 1).toString)) = true
                · have htrimmed :
                      offsetText = trimAsciiString offsetText /\
                        (baseWithClose.dropEnd 1).toString =
                          trimAsciiString (baseWithClose.dropEnd 1).toString := by
                    simpa only [Bool.and_eq_true, decide_eq_true_eq] using htrim
                  rw [if_pos htrim] at h
                  cases hoffset : parseSignedByteField offsetText with
                  | error err =>
                      simp [Bind.bind, Except.bind, hoffset] at h
                  | ok parsedOffset =>
                      cases hbase : parseReg (baseWithClose.dropEnd 1).copy with
                      | error err =>
                          simp [Bind.bind, Except.bind, hoffset, hbase] at h
                      | ok parsedBase =>
                          have hresult :
                              (parsedOffset, parsedBase) = (offset, base) := by
                            simpa [Bind.bind, Except.instMonad, Except.bind, hoffset, hbase]
                              using h
                          cases hresult
                          refine .intro hparts hclose rfl ?_ ?_
                            (parseSignedByteField_sound hoffset) (parseReg_sound hbase)
                          · simpa [trimAsciiString] using htrimmed.1
                          · simpa [trimAsciiString] using htrimmed.2
                · rw [if_neg htrim] at h
                  simp at h
              · rw [if_neg hclose] at h
                simp at h

theorem parseBranchOperand_sound {source : String} {operand : BranchOperand}
    (h : parseBranchOperand source = .ok operand) :
    Spec.BranchOperandTokenDenotes (Spec.normalizeToken source) operand := by
  change Spec.BranchOperandTokenDenotes (trimAsciiString source) operand
  unfold parseBranchOperand at h
  cases hparsed : parseSignedByteField (trimAsciiString source) with
  | ok offset =>
      have hresult : BranchOperand.raw offset = operand := by
        simpa [hparsed] using h
      subst operand
      exact .raw (parseSignedByteField_sound hparsed)
  | error err =>
      by_cases hlabel :
          (!numericLikeToken (trimAsciiString source) &&
            validLabelName (trimAsciiString source)) = true
      · have hresult : BranchOperand.label (trimAsciiString source) = operand := by
          simpa [hparsed, hlabel] using h
        subst operand
        apply Spec.BranchOperandTokenDenotes.label
        simp only [Bool.and_eq_true] at hlabel
        exact validLabelName_sound hlabel.2
      · simp [hparsed, hlabel] at h

theorem parseGotoOperand_sound {source : String} {operand : GotoOperand}
    (h : parseGotoOperand source = .ok operand) :
    Spec.GotoOperandTokenDenotes (Spec.normalizeToken source) operand := by
  change Spec.GotoOperandTokenDenotes (trimAsciiString source) operand
  unfold parseGotoOperand at h
  cases hparsed : parseSigned24Field (trimAsciiString source) with
  | ok offset =>
      have hresult : GotoOperand.raw offset = operand := by
        simpa [hparsed] using h
      subst operand
      exact .raw (parseSigned24Field_sound hparsed)
  | error err =>
      by_cases hlabel :
          (!numericLikeToken (trimAsciiString source) &&
            validLabelName (trimAsciiString source)) = true
      · have hresult : GotoOperand.label (trimAsciiString source) = operand := by
          simpa [hparsed, hlabel] using h
        subst operand
        apply Spec.GotoOperandTokenDenotes.label
        simp only [Bool.and_eq_true] at hlabel
        exact validLabelName_sound hlabel.2
      · simp [hparsed, hlabel] at h

end Correctness
end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
