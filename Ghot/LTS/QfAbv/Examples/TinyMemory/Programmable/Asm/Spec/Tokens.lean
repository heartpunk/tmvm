import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.String
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Syntax

/-!
Independent token denotations for the programmable TinyMemory assembly language.

These relations state mathematical and character-level meaning. They do not
mention executable parser success.
-/

namespace Ghot
namespace LTS
namespace QfAbv
namespace Examples
namespace TinyMemory
namespace Programmable
namespace Asm
namespace Spec

open Encoding

inductive ListDenotes (relation : α -> β -> Prop) : List α -> List β -> Prop where
  | nil : ListDenotes relation [] []
  | cons {left : α} {right : β} {lefts : List α} {rights : List β}
      (head : relation left right)
      (tail : ListDenotes relation lefts rights) :
      ListDenotes relation (left :: lefts) (right :: rights)

def AsciiWhitespace (c : Char) : Prop :=
  c = ' ' \/ c.toNat = 9 \/ c.toNat = 10 \/ c.toNat = 13

/-- The standard-library normalization applied at each assembler token boundary. -/
def normalizeToken (token : String) : String :=
  token.trimAscii.toString

def DecimalDigitDenotes (c : Char) (digit : Nat) : Prop :=
  48 <= c.toNat /\ c.toNat <= 57 /\ digit = c.toNat - 48

def HexDigitDenotes (c : Char) (digit : Nat) : Prop :=
  DecimalDigitDenotes c digit \/
  (65 <= c.toNat /\ c.toNat <= 70 /\ digit = c.toNat - 55) \/
  (97 <= c.toNat /\ c.toNat <= 102 /\ digit = c.toNat - 87)

def DigitDenotes (base : Nat) (c : Char) (digit : Nat) : Prop :=
  HexDigitDenotes c digit /\ digit < base

inductive DigitsAccDenote (base : Nat) : List Char -> Nat -> Nat -> Prop where
  | nil (acc : Nat) : DigitsAccDenote base [] acc acc
  | cons {c : Char} {rest : List Char} {acc digit value : Nat}
      (hdigit : DigitDenotes base c digit)
      (hrest : DigitsAccDenote base rest (acc * base + digit) value) :
      DigitsAccDenote base (c :: rest) acc value

def DigitsDenote (base : Nat) (chars : List Char) (value : Nat) : Prop :=
  chars != [] /\ DigitsAccDenote base chars 0 value

inductive SignedDecimalTokenDenotes : String -> Int -> Prop where
  | nonnegative {token : String} {value : Nat}
      (hminus : token.startsWith "-" = false)
      (hdigits : DigitsDenote 10 token.toList value) :
      SignedDecimalTokenDenotes token (Int.ofNat value)
  | negative {token : String} {value : Nat}
      (hminus : token.startsWith "-" = true)
      (hdigits : DigitsDenote 10 (token.drop 1).toString.toList value) :
      SignedDecimalTokenDenotes token (-(Int.ofNat value))

inductive IntegerTokenDenotes : String -> Int -> Prop where
  | plain {token : String} {value : Int}
      (hplus : token.startsWith "+" = false)
      (h : SignedDecimalTokenDenotes token value) :
      IntegerTokenDenotes token value
  | positive {token : String} {value : Nat}
      (hplus : token.startsWith "+" = true)
      (hdigits : DigitsDenote 10 (token.drop 1).toString.toList value) :
      IntegerTokenDenotes token (Int.ofNat value)

inductive HexTokenDenotes : String -> Nat -> Prop where
  | lower {token : String} {value : Nat}
      (hlower : token.startsWith "0x" = true)
      (hdigits : DigitsDenote 16 (token.drop 2).toString.toList value) :
      HexTokenDenotes token value
  | upper {token : String} {value : Nat}
      (hlower : token.startsWith "0x" = false)
      (hupper : token.startsWith "0X" = true)
      (hdigits : DigitsDenote 16 (token.drop 2).toString.toList value) :
      HexTokenDenotes token value

inductive SignedByteTokenDenotes : String -> Byte -> Prop where
  | decimal {token : String} {value : Int}
      (hvalue : SignedDecimalTokenDenotes token value)
      (hlower : (-128 : Int) <= value) (hupper : value <= 127) :
      SignedByteTokenDenotes token (BitVec.ofInt byteWidth value)
  | hex {token : String} {value : Nat}
      (hvalue : HexTokenDenotes token value) (hupper : value <= 255) :
      SignedByteTokenDenotes token (BitVec.ofNat byteWidth value)

inductive RawByteTokenDenotes : String -> Byte -> Prop where
  | decimal {token : String} {value : Int}
      (hvalue : IntegerTokenDenotes token value)
      (hlower : (0 : Int) <= value) (hupper : value <= 255) :
      RawByteTokenDenotes token (BitVec.ofInt byteWidth value)
  | hex {token : String} {value : Nat}
      (hvalue : HexTokenDenotes token value) (hupper : value <= 255) :
      RawByteTokenDenotes token (BitVec.ofNat byteWidth value)

inductive Off24TokenDenotes : String -> BitVec 24 -> Prop where
  | decimal {token : String} {value : Int}
      (hvalue : IntegerTokenDenotes token value)
      (hlower : (-8388608 : Int) <= value)
      (hupper : value <= 8388607) :
      Off24TokenDenotes token (BitVec.ofInt 24 value)
  | hex {token : String} {value : Nat}
      (hvalue : HexTokenDenotes token value) (hupper : value <= 0xffffff) :
      Off24TokenDenotes token (BitVec.ofNat 24 value)

inductive RegisterTokenDenotes : String -> RegIndex -> Prop where
  | x0 : RegisterTokenDenotes "x0" 0#3
  | x1 : RegisterTokenDenotes "x1" 1#3
  | x2 : RegisterTokenDenotes "x2" 2#3
  | x3 : RegisterTokenDenotes "x3" 3#3
  | x4 : RegisterTokenDenotes "x4" 4#3
  | x5 : RegisterTokenDenotes "x5" 5#3
  | x6 : RegisterTokenDenotes "x6" 6#3
  | x7 : RegisterTokenDenotes "x7" 7#3

def LabelStartDenotes (c : Char) : Prop :=
  (65 <= c.toNat /\ c.toNat <= 90) \/
  (97 <= c.toNat /\ c.toNat <= 122) \/
  c = '_' \/ c = '.' \/ c = '$'

def LabelRestDenotes (c : Char) : Prop :=
  LabelStartDenotes c \/ (48 <= c.toNat /\ c.toNat <= 57)

inductive LabelTokenDenotes (token name : String) : Prop where
  | intro {head : Char} {rest : List Char}
      (exact : token = name)
      (chars : name.toList = head :: rest)
      (start : LabelStartDenotes head)
      (tail : forall c, c ∈ rest -> LabelRestDenotes c) :
      LabelTokenDenotes token name

inductive MemoryTokenDenotes (token : String) (base : RegIndex)
    (offset : Byte) : Prop where
  | intro {offsetText baseWithClose baseText : String}
      (split : splitOnChar token '(' = [offsetText, baseWithClose])
      (close : baseWithClose.endsWith ")" = true)
      (baseText_eq : baseText = (baseWithClose.dropEnd 1).toString)
      (offsetTrimmed : offsetText = offsetText.trimAscii.toString)
      (baseTrimmed : baseText = baseText.trimAscii.toString)
      (offsetDenotes : SignedByteTokenDenotes (normalizeToken offsetText) offset)
      (baseDenotes : RegisterTokenDenotes (normalizeToken baseText) base) :
      MemoryTokenDenotes token base offset

inductive BranchOperandTokenDenotes : String -> BranchOperand -> Prop where
  | raw {token : String} {offset : Byte}
      (h : SignedByteTokenDenotes (normalizeToken token) offset) :
      BranchOperandTokenDenotes token (.raw offset)
  | label {token : String}
      (h : LabelTokenDenotes token token) :
      BranchOperandTokenDenotes token (.label token)

inductive GotoOperandTokenDenotes : String -> GotoOperand -> Prop where
  | raw {token : String} {offset : BitVec 24}
      (h : Off24TokenDenotes (normalizeToken token) offset) :
      GotoOperandTokenDenotes token (.raw offset)
  | label {token : String}
      (h : LabelTokenDenotes token token) :
      GotoOperandTokenDenotes token (.label token)

end Spec
end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
