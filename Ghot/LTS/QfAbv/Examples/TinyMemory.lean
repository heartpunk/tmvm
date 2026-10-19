import Ghot.QfAbv.Eval
import Ghot.LTS.QfAbv.SymbolicTransitionSystem

/-!
Historical fixed TinyMemory example.

This module defines the older fixed five-site TinyMemory transition system. It
is retained only as reference material for the migration history and for the
programmable fixture it inspired. It is not imported by the aggregate examples
module, not wired into the executable, and not the current TinyMemory semantic
authority or trust basis. Use
`Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable` for the active programmable
machine.
-/

namespace Ghot
namespace LTS
namespace QfAbv

open _root_.Ghot.QfAbv

namespace Examples
namespace TinyMemory

/-- Keep widths tiny so exhaustive concrete checks remain cheap. -/
def wordWidth : Nat := 8

def addrWidth : Nat := 4

abbrev Word := BitVec wordWidth
abbrev Addr := BitVec addrWidth
abbrev Mem := _root_.Ghot.QfAbv.Mem addrWidth wordWidth

/-- The first tiny program's control sites.

The intended later program is:

```text
load  : r0 := mem[r1]
branch: if r0 == 0 then halt else add
add   : r0 := r0 + 1
store : mem[r1] := r0
halt  : terminal site
```

Only the sites are fixed in this scaffold commit; instruction/edge semantics
come later.
-/
inductive Site where
  | load
  | branch
  | add
  | store
  | halt
  deriving DecidableEq, Repr

/-- Value register. -/
def r0Decl : Decl := { name := "r0", sort := .bv wordWidth }

/-- Address register. -/
def r1Decl : Decl := { name := "r1", sort := .bv addrWidth }

/-- Real memory: finite-width addresses to finite-width words. -/
def memDecl : Decl := { name := "mem", sort := .array addrWidth wordWidth }

/-- Tiny QF_ABV environment context. Order is part of the representation boundary. -/
def Γ : Ctx := [r0Decl, r1Decl, memDecl]

example : Γ.map Decl.name = ["r0", "r1", "mem"] := rfl

/-- `r0` is the first declaration in `Γ`. -/
def r0Var : Var Γ (.bv wordWidth) := Var.here

/-- `r1` is the second declaration in `Γ`. -/
def r1Var : Var Γ (.bv addrWidth) := Var.there Var.here

/-- `mem` is the third declaration in `Γ`. -/
def memVar : Var Γ (.array addrWidth wordWidth) := Var.there (Var.there Var.here)

def r0Expr : Expr Γ (.bv wordWidth) := Expr.var r0Var

def r1Expr : Expr Γ (.bv addrWidth) := Expr.var r1Var

def memExpr : Expr Γ (.array addrWidth wordWidth) := Expr.var memVar

/-- Empty memory used by examples. -/
def zeroMem : Mem := fun _ => 0#8

/-- Memory with one distinguished cell overridden. -/
def memWith (addr : Addr) (value : Word) : Mem :=
  Eval.memStore zeroMem addr value

/-- Concrete environment constructor for the tiny context. -/
def env (r0 : Word) (r1 : Addr) (mem : Mem) : Env Γ :=
  Env.cons r0 <| Env.cons r1 <| Env.cons mem Env.nil

/-- Concrete transition-system configuration constructor. -/
def configAt (control : Site) (r0 : Word) (r1 : Addr) (mem : Mem) : Config Site Γ :=
  { control := control, env := env r0 r1 mem }

/-- Initial configuration whose loaded memory value will be zero. -/
def zeroLoadConfig : Config Site Γ :=
  configAt .load 0#8 3#4 zeroMem

/-- Initial configuration whose loaded memory value will be nonzero. -/
def nonzeroLoadConfig : Config Site Γ :=
  configAt .load 0#8 3#4 (memWith 3#4 41#8)

example : Env.lookup zeroLoadConfig.env r0Var = 0#8 := by rfl
example : Env.lookup zeroLoadConfig.env r1Var = 3#4 := by rfl
example : Env.lookup zeroLoadConfig.env memVar 3#4 = 0#8 := by rfl

example : Env.lookup nonzeroLoadConfig.env memVar 3#4 = 41#8 := by rfl
example : Env.lookup nonzeroLoadConfig.env memVar 2#4 = 0#8 := by rfl


/-! ## Hand-coded tiny transition system `C`

This is the concrete symbolic-transition-system program for the tiny memory
example. It is still hand-coded: there is no generic symbolic-execution configuration,
no extraction loop, and no clasp claim in this module.
-/

def nextLoad : Expr Γ (.bv wordWidth) :=
  Expr.select addrWidth wordWidth memExpr r1Expr

/-- `r0 == 0`; used by the branch site. -/
def zeroGuard : Expr Γ .bool :=
  Expr.eqBv wordWidth r0Expr (Expr.bvLit wordWidth 0)

/-- `r0 != 0`; complement branch. -/
def nonzeroGuard : Expr Γ .bool :=
  Expr.boolNot zeroGuard

/-- `r0 + 1`, modulo `wordWidth`. -/
def incR0 : Expr Γ (.bv wordWidth) :=
  Expr.bvBin .add wordWidth r0Expr (Expr.bvLit wordWidth 1)

/-- `mem[r1 := r0]`. -/
def storeR0 : Expr Γ (.array addrWidth wordWidth) :=
  Expr.store addrWidth wordWidth memExpr r1Expr r0Expr

/-- Load instruction: `r0 := mem[r1]`; other components unchanged. -/
def loadUpdate : StateUpdate Γ Γ :=
  StateUpdate.cons nextLoad <|
  StateUpdate.cons r1Expr <|
  StateUpdate.cons memExpr <|
  StateUpdate.nil

/-- Branch instructions do not modify the QF_ABV environment. -/
def identityUpdate : StateUpdate Γ Γ :=
  StateUpdate.cons r0Expr <|
  StateUpdate.cons r1Expr <|
  StateUpdate.cons memExpr <|
  StateUpdate.nil

/-- Add instruction: `r0 := r0 + 1`; address and memory unchanged. -/
def addUpdate : StateUpdate Γ Γ :=
  StateUpdate.cons incR0 <|
  StateUpdate.cons r1Expr <|
  StateUpdate.cons memExpr <|
  StateUpdate.nil

/-- Store instruction: `mem[r1] := r0`; registers unchanged. -/
def storeUpdate : StateUpdate Γ Γ :=
  StateUpdate.cons r0Expr <|
  StateUpdate.cons r1Expr <|
  StateUpdate.cons storeR0 <|
  StateUpdate.nil

def trueLabel (update : StateUpdate Γ Γ) : SymbolicLabel Γ where
  guard := Expr.boolLit true
  update := update

def loadLabel : SymbolicLabel Γ := trueLabel loadUpdate

def zeroBranchLabel : SymbolicLabel Γ where
  guard := zeroGuard
  update := identityUpdate

def nonzeroBranchLabel : SymbolicLabel Γ where
  guard := nonzeroGuard
  update := identityUpdate

def addLabel : SymbolicLabel Γ := trueLabel addUpdate

def storeLabel : SymbolicLabel Γ := trueLabel storeUpdate

def loadTransition : SymbolicTransition Site Γ where
  src := .load
  tgt := some .branch
  label := loadLabel

def zeroBranchTransition : SymbolicTransition Site Γ where
  src := .branch
  tgt := some .halt
  label := zeroBranchLabel

def nonzeroBranchTransition : SymbolicTransition Site Γ where
  src := .branch
  tgt := some .add
  label := nonzeroBranchLabel

def addTransition : SymbolicTransition Site Γ where
  src := .add
  tgt := some .store
  label := addLabel

def storeTransition : SymbolicTransition Site Γ where
  src := .store
  tgt := some .halt
  label := storeLabel

/-- Hand-coded tiny memory transition system `C`. -/
def C : SymbolicTransitionSystem Site Γ (SymbolicTransition Site Γ) where
  edgeSemantics := SymbolicTransition.edgeSemantics
  transAt
    | .load => [loadTransition]
    | .branch => [zeroBranchTransition, nonzeroBranchTransition]
    | .add => [addTransition]
    | .store => [storeTransition]
    | .halt => []

@[simp] theorem C_edgeSemantics :
    C.edgeSemantics = SymbolicTransition.edgeSemantics := rfl

/-- The hand-coded TinyMemory transition system stores every edge in the bucket
matching its source control site. -/
theorem C_wellFormed : C.WellFormed := by
  intro c t hmem
  cases c <;> simp [C] at hmem
  · subst t
    rfl
  · rcases hmem with h | h <;> subst t <;> rfl
  · subst t
    rfl
  · subst t
    rfl

/-! ## Concrete checks for the hand-coded transition system -/

def afterLoadZero : Config Site Γ :=
  loadTransition.nextConfig zeroLoadConfig

def afterLoadNonzero : Config Site Γ :=
  loadTransition.nextConfig nonzeroLoadConfig

def afterZeroBranch : Config Site Γ :=
  zeroBranchTransition.nextConfig afterLoadZero

def afterNonzeroBranch : Config Site Γ :=
  nonzeroBranchTransition.nextConfig afterLoadNonzero

def afterAdd : Config Site Γ :=
  addTransition.nextConfig afterNonzeroBranch

def afterStore : Config Site Γ :=
  storeTransition.nextConfig afterAdd

example : afterLoadZero.control = .branch := rfl
example : Env.lookup afterLoadZero.env r0Var = 0#8 := by rfl

example : Eval.evalBool afterLoadZero.env zeroGuard = true := by native_decide
example : Eval.evalBool afterLoadZero.env nonzeroGuard = false := by native_decide
example : afterZeroBranch.control = .halt := rfl

example : afterLoadNonzero.control = .branch := rfl
example : Env.lookup afterLoadNonzero.env r0Var = 41#8 := by rfl

example : Eval.evalBool afterLoadNonzero.env zeroGuard = false := by native_decide
example : Eval.evalBool afterLoadNonzero.env nonzeroGuard = true := by native_decide
example : afterNonzeroBranch.control = .add := rfl

example : afterAdd.control = .store := rfl
example : Env.lookup afterAdd.env r0Var = 42#8 := by rfl

example : afterStore.control = .halt := rfl
example : Env.lookup afterStore.env memVar 3#4 = 42#8 := by rfl
example : Env.lookup afterStore.env memVar 2#4 = 0#8 := by rfl

/-- The load edge denotes the concrete zero-load step. -/
theorem load_denotes_zero :
    loadTransition.denotes zeroLoadConfig afterLoadZero := by
  constructor
  · rfl
  constructor
  · native_decide
  · rfl

/-- The zero branch denotes the concrete branch-to-halt step. -/
theorem zero_branch_denotes :
    zeroBranchTransition.denotes afterLoadZero afterZeroBranch := by
  constructor
  · rfl
  constructor
  · native_decide
  · rfl

/-- The nonzero branch denotes the concrete branch-to-add step. -/
theorem nonzero_branch_denotes :
    nonzeroBranchTransition.denotes afterLoadNonzero afterNonzeroBranch := by
  constructor
  · rfl
  constructor
  · native_decide
  · rfl

/-- The add edge denotes the concrete increment step. -/
theorem add_denotes :
    addTransition.denotes afterNonzeroBranch afterAdd := by
  constructor
  · rfl
  constructor
  · native_decide
  · rfl

/-- The store edge denotes the concrete memory-write step. -/
theorem store_denotes :
    storeTransition.denotes afterAdd afterStore := by
  constructor
  · rfl
  constructor
  · native_decide
  · rfl

example : C.toLTS.Tr zeroLoadConfig loadTransition afterLoadZero := by
  exact ⟨by simp [C, zeroLoadConfig, configAt], load_denotes_zero⟩

example : C.toLTS.Tr afterLoadZero zeroBranchTransition afterZeroBranch := by
  exact ⟨by simp [C, afterLoadZero, loadTransition, SymbolicTransition.nextConfig],
    zero_branch_denotes⟩

example : C.toLTS.Tr afterLoadNonzero nonzeroBranchTransition afterNonzeroBranch := by
  exact ⟨by simp [C, afterLoadNonzero, loadTransition, SymbolicTransition.nextConfig],
    nonzero_branch_denotes⟩

example : C.toLTS.Tr afterNonzeroBranch addTransition afterAdd := by
  exact ⟨by simp [C, afterNonzeroBranch, nonzeroBranchTransition,
    SymbolicTransition.nextConfig], add_denotes⟩

example : C.toLTS.Tr afterAdd storeTransition afterStore := by
  exact ⟨by simp [C, afterAdd, addTransition, SymbolicTransition.nextConfig],
    store_denotes⟩

end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
