import Ghot.QfAbv.ArrayValue
import Ghot.QfAbv.Eval.FastSimplify
import Ghot.QfAbv.Update

namespace Ghot
namespace QfAbv

namespace Fast

/-- Executable semantic carrier used by the fast evaluator backend.

Arrays use `ArrayValue` so concrete select/store execution does not collapse
into opaque Lean function closures. -/
abbrev FastDenote : TermSort → Type
  | .bool => Bool
  | .bv w => BitVec w
  | .array iw vw => ArrayValue iw vw

namespace FastDenote

/-- Reference denotation of a fast executable value into the old semantic
carrier. This is proof/reference boundary material, not a hot-path evaluator. -/
def denote : {s : TermSort} → FastDenote s → Denote s
  | .bool, b => b
  | .bv _, v => v
  | .array _ _, arr => ArrayValue.denote arr

end FastDenote

/-- Per-sort equality of old denotations. Array equality is extensional. -/
def DenoteEq : {s : TermSort} → Denote s → Denote s → Prop
  | .bool, a, b => a = b
  | .bv _, a, b => a = b
  | .array _ _, a, b => ∀ key, a key = b key

namespace DenoteEq

/-- Convert per-sort denotation equality to Lean equality. Arrays use
functional extensionality. -/
theorem to_eq {s : TermSort} {a b : Denote s} : DenoteEq a b → a = b := by
  cases s with
  | bool => intro h; exact h
  | bv _ => intro h; exact h
  | array _ _ => intro h; funext key; exact h key

theorem of_eq {s : TermSort} {a b : Denote s} (h : a = b) : DenoteEq a b := by
  subst h
  cases s <;> simp [DenoteEq]

end DenoteEq

/-- Runtime fast value: data only. The source expression lives in a fixed
provenance/source context `Γsrc`; proof obligations live in `Sound`. -/
structure FastVal (Γsrc : Ctx) (s : TermSort) where
  source : Expr Γsrc s
  exec : FastDenote s

namespace FastVal

/-- Reference denotation of a fast value's executable component. -/
def denote {Γsrc : Ctx} {s : TermSort} (value : FastVal Γsrc s) : Denote s :=
  FastDenote.denote value.exec

/-- Soundness of a fast value against its retained source expression. -/
def Sound {Γsrc : Ctx} {s : TermSort} (srcEnv : Env Γsrc)
    (value : FastVal Γsrc s) : Prop :=
  DenoteEq value.denote (_root_.Ghot.QfAbv.Eval.eval srcEnv value.source)

end FastVal

/-- Runtime fast environment: variables in current context `Γcur` map to fast
values whose sources all live in a fixed provenance context `Γsrc`. This is
what lets state updates keep old/pre-state source expressions while producing a
new runtime environment shape. -/
structure FastEnv (Γsrc Γcur : Ctx) where
  lookup : {s : TermSort} → Var Γcur s → FastVal Γsrc s

namespace FastEnv

/-- Empty fast environment. -/
def nil {Γsrc : Ctx} : FastEnv Γsrc [] :=
  { lookup := fun x => nomatch x }

/-- Helper for projecting a context-shaped executable lookup to an old `Env`. -/
def toEnvFromExec : {Γcur : Ctx} →
    (∀ {s : TermSort}, Var Γcur s → FastDenote s) → Env Γcur
  | [], _ => Env.nil
  | _ :: _, get => Env.cons (FastDenote.denote (get Var.here))
      (toEnvFromExec (fun x => get (Var.there x)))

theorem lookup_toEnvFromExec : {Γcur : Ctx} →
    (get : ∀ {s : TermSort}, Var Γcur s → FastDenote s) →
    {s : TermSort} → (x : Var Γcur s) →
    Env.lookup (toEnvFromExec get) x = FastDenote.denote (get x)
  | [], _, _, x => nomatch x
  | _ :: _, _, _, .here => rfl
  | _ :: _, get, _, .there x => lookup_toEnvFromExec (fun y => get (Var.there y)) x

/-- Project a fast environment to the old reference environment.

This function is for proofs/reference boundaries. It MUST NOT be used by the
fast runner hot path for guard/update evaluation. -/
def toEnv {Γsrc Γcur : Ctx} (env : FastEnv Γsrc Γcur) : Env Γcur :=
  toEnvFromExec (fun x => (env.lookup x).exec)

/-- Lookup agreement between a fast environment and its reference projection. -/
theorem lookup_toEnv {Γsrc Γcur : Ctx} (env : FastEnv Γsrc Γcur)
    {s : TermSort} (x : Var Γcur s) :
    Env.lookup (toEnv env) x = FastDenote.denote (env.lookup x).exec :=
  lookup_toEnvFromExec (fun x => (env.lookup x).exec) x

/-- External soundness predicate for fast environments. Each current variable's
retained source must denote its executable value under `srcEnv`. -/
def Sound {Γsrc Γcur : Ctx} (srcEnv : Env Γsrc) (env : FastEnv Γsrc Γcur) : Prop :=
  ∀ {s : TermSort} (x : Var Γcur s), FastVal.Sound srcEnv (env.lookup x)

/-- Extend a fast environment with a new current-context value. The value's
source remains in the same fixed provenance context. -/
def extend {Γsrc Γcur : Ctx} {d : Decl} (value : FastVal Γsrc d.sort)
    (env : FastEnv Γsrc Γcur) : FastEnv Γsrc (d :: Γcur) :=
  { lookup := fun
      | Var.here => value
      | Var.there x => env.lookup x }

@[simp] theorem toEnv_extend {Γsrc Γcur : Ctx} {d : Decl}
    (value : FastVal Γsrc d.sort) (env : FastEnv Γsrc Γcur) :
    toEnv (extend value env) = Env.cons (FastVal.denote value) (toEnv env) := by
  rfl

/-- Extending a sound fast environment preserves lookup agreement. -/
theorem extend_sound {Γsrc Γcur : Ctx} {d : Decl} {srcEnv : Env Γsrc}
    (value : FastVal Γsrc d.sort)
    (env : FastEnv Γsrc Γcur) :
    FastVal.Sound srcEnv value → Sound srcEnv env → Sound srcEnv (extend value env) := by
  intro hvalue henv
  intro s x
  cases x with
  | here => exact hvalue
  | there x => exact henv x

end FastEnv

/-- Concrete bit-vector source keys recognized by the initial array-source
canonical grammar. -/
inductive ConcreteBv : Expr Γ (.bv w) → Prop where
  | lit (v : Nat) : ConcreteBv (Expr.bvLit w v)

/-- Canonical array source grammar for the first fast-evaluator backend.

The grammar deliberately stays narrow: constant arrays, concrete-key store
chains, array-valued conditionals with canonical branches, and variables. -/
inductive ArraySourceCanonical : Expr Γ (.array iw vw) → Prop where
  | var (x : Var Γ (.array iw vw)) : ArraySourceCanonical (Expr.var x)
  | constArray (default : Expr Γ (.bv vw)) :
      ArraySourceCanonical (Expr.constArray iw vw default)
  | store {base : Expr Γ (.array iw vw)} {key : Expr Γ (.bv iw)}
      {value : Expr Γ (.bv vw)} :
      ArraySourceCanonical base → ConcreteBv key →
      ArraySourceCanonical (Expr.store iw vw base key value)
  | memcpyMemory {memory : Expr Γ (.array 64 8)}
      {destination source count : Expr Γ (.bv 64)} :
      ArraySourceCanonical memory →
      ArraySourceCanonical (Expr.memcpyMemory memory destination source count)
  | ite {cond : Expr Γ .bool} {thenBranch elseBranch : Expr Γ (.array iw vw)} :
      ArraySourceCanonical thenBranch → ArraySourceCanonical elseBranch →
      ArraySourceCanonical (Expr.ite cond thenBranch elseBranch)

/-- Fast array source/executable agreement. The executable array must agree
extensionally with the retained canonical source under the source environment. -/
def FastArrayInvariant {Γsrc : Ctx} (srcEnv : Env Γsrc)
    (source : Expr Γsrc (.array iw vw)) (exec : ArrayValue iw vw) : Prop :=
  ArraySourceCanonical source ∧
    ∀ key, ArrayValue.select exec key = _root_.Ghot.QfAbv.Eval.eval srcEnv source key

namespace FastArrayInvariant

/-- Constant arrays satisfy the initial array invariant when the executable
array default is the evaluated source default. -/
theorem constArray {Γsrc : Ctx} (srcEnv : Env Γsrc) (default : Expr Γsrc (.bv vw)) :
    FastArrayInvariant srcEnv (Expr.constArray iw vw default)
      (ArrayValue.const (_root_.Ghot.QfAbv.Eval.eval srcEnv default)) := by
  constructor
  · exact ArraySourceCanonical.constArray default
  · intro key
    simp [_root_.Ghot.QfAbv.Eval.eval, _root_.Ghot.QfAbv.Eval.memConst, ArrayValue.select_const]

/-- Concrete-key stores preserve the initial array invariant. -/
theorem store {Γsrc : Ctx} {base : Expr Γsrc (.array iw vw)} {exec : ArrayValue iw vw}
    {key : Expr Γsrc (.bv iw)} {value : Expr Γsrc (.bv vw)} (srcEnv : Env Γsrc)
    (hbase : FastArrayInvariant srcEnv base exec) (hkey : ConcreteBv key) :
    FastArrayInvariant srcEnv (Expr.store iw vw base key value)
      (ArrayValue.store exec (_root_.Ghot.QfAbv.Eval.eval srcEnv key) (_root_.Ghot.QfAbv.Eval.eval srcEnv value)) := by
  rcases hbase with ⟨hcanon, hdenote⟩
  constructor
  · exact ArraySourceCanonical.store hcanon hkey
  · intro query
    by_cases h : query = _root_.Ghot.QfAbv.Eval.eval srcEnv key
    · subst query
      simp [_root_.Ghot.QfAbv.Eval.eval, _root_.Ghot.QfAbv.Eval.memStore]
    · rw [ArrayValue.select_store_other exec (_root_.Ghot.QfAbv.Eval.eval srcEnv value) h]
      simp [_root_.Ghot.QfAbv.Eval.eval, _root_.Ghot.QfAbv.Eval.memStore, h, hdenote query]

/-- Parametric snapshot copy preserves the canonical source grammar and agrees
pointwise with the reference expression semantics. -/
theorem memcpyMemory {Γsrc : Ctx} {memory : Expr Γsrc (.array 64 8)}
    {exec : ArrayValue 64 8} (srcEnv : Env Γsrc)
    (destination source count : Expr Γsrc (.bv 64))
    (hmemory : FastArrayInvariant srcEnv memory exec) :
    FastArrayInvariant srcEnv
      (Expr.memcpyMemory memory destination source count)
      (ArrayValue.memcpy exec
        (_root_.Ghot.QfAbv.Eval.eval srcEnv destination)
        (_root_.Ghot.QfAbv.Eval.eval srcEnv source)
        (_root_.Ghot.QfAbv.Eval.eval srcEnv count)) := by
  rcases hmemory with ⟨hcanonical, hdenote⟩
  constructor
  · exact ArraySourceCanonical.memcpyMemory hcanonical
  · intro query
    change ArrayValue.denote
        (ArrayValue.memcpy exec
          (_root_.Ghot.QfAbv.Eval.eval srcEnv destination)
          (_root_.Ghot.QfAbv.Eval.eval srcEnv source)
          (_root_.Ghot.QfAbv.Eval.eval srcEnv count)) query = _
    rw [ArrayValue.denote_memcpy_apply]
    simp only [_root_.Ghot.QfAbv.Eval.eval, _root_.Ghot.QfAbv.Eval.memcpyMemory,
      ArrayValue.inRange]
    change (if (query - _root_.Ghot.QfAbv.Eval.eval srcEnv destination).ult
        (_root_.Ghot.QfAbv.Eval.eval srcEnv count)
      then ArrayValue.select exec
        (_root_.Ghot.QfAbv.Eval.eval srcEnv source +
          (query - _root_.Ghot.QfAbv.Eval.eval srcEnv destination))
      else ArrayValue.select exec query) = _
    split
    · exact hdenote (_root_.Ghot.QfAbv.Eval.eval srcEnv source +
        (query - _root_.Ghot.QfAbv.Eval.eval srcEnv destination))
    · exact hdenote query

end FastArrayInvariant

namespace Eval

@[inline] def BvBinOp.apply (w : Nat) (op : BvBinOp) (a b : BitVec w) : BitVec w :=
  _root_.Ghot.QfAbv.Eval.BvBinOp.apply w op a b

mutual

/-- Fast executable evaluation of typed QF_ABV expressions.

The evaluator consumes `FastEnv` directly. It does not project through
`FastEnv.toEnv` or call the old `_root_.Ghot.QfAbv.Eval.eval` on the hot path. -/
def eval : {Γsrc Γcur : Ctx} → FastEnv Γsrc Γcur → {s : TermSort} → Expr Γcur s → FastVal Γsrc s
  | _, _, env, _, Expr.var x => env.lookup x
  | _, _, _, .bool, Expr.boolLit b => { source := Expr.boolLit b, exec := b }
  | _, _, _, .bv w, Expr.bvLit _ v => { source := Expr.bvLit w v, exec := BitVec.ofNat w v }
  | _, _, env, .array iw vw, Expr.constArray _ _ value =>
      let value' := eval env value
      { source := Expr.constArray iw vw value'.source
        exec := ArrayValue.const value'.exec }
  | _, _, env, .bool, Expr.boolNot p =>
      let p' := eval env p
      { source := Expr.boolNot p'.source, exec := !p'.exec }
  | _, _, env, .bool, Expr.boolAnd p q =>
      let p' := eval env p
      let q' := eval env q
      { source := Expr.boolAnd p'.source q'.source, exec := p'.exec && q'.exec }
  | _, _, env, .bool, Expr.boolOr p q =>
      let p' := eval env p
      let q' := eval env q
      { source := Expr.boolOr p'.source q'.source, exec := p'.exec || q'.exec }
  | _, _, env, _, Expr.ite c t e =>
      let c' := eval env c
      if c'.exec then eval env t else eval env e
  | _, _, env, .bv w, Expr.bvBin op _ a b =>
      let a' := eval env a
      let b' := eval env b
      { source := Expr.bvBin op w a'.source b'.source
        exec := BvBinOp.apply w op a'.exec b'.exec }
  | _, _, env, .bv _, Expr.bvNot _ e =>
      let e' := eval env e
      { source := Expr.bvNot _ e'.source, exec := ~~~ e'.exec }
  | _, _, env, .bv _, Expr.zeroExt w n e =>
      let e' := eval env e
      { source := Expr.zeroExt w n e'.source
        exec := BitVec.zeroExtend (w + n) e'.exec }
  | _, _, env, .bv _, Expr.signExt w n e =>
      let e' := eval env e
      { source := Expr.signExt w n e'.source
        exec := BitVec.signExtend (w + n) e'.exec }
  | _, _, env, .bv _, Expr.extract spec e =>
      let e' := eval env e
      { source := Expr.extract spec e'.source
        exec := BitVec.extractLsb spec.hi spec.lo e'.exec }
  | _, _, env, .bv _, Expr.concat wHi wLo l r =>
      let l' := eval env l
      let r' := eval env r
      { source := Expr.concat wHi wLo l'.source r'.source
        exec := l'.exec ++ r'.exec }
  | _, _, env, .bv _, Expr.select iw vw mem key =>
      let mem' := eval env mem
      let key' := eval env key
      { source := Simplify.select iw vw mem'.source key'.source
        exec := ArrayValue.select mem'.exec key'.exec }
  | _, _, env, .array iw vw, Expr.store _ _ mem key value =>
      let mem' := eval env mem
      let key' := eval env key
      let value' := eval env value
      { source := Simplify.store iw vw mem'.source key'.source value'.source
        exec := ArrayValue.store mem'.exec key'.exec value'.exec }
  | _, _, env, .array 64 8, Expr.memcpyMemory mem destination source count =>
      let mem' := eval env mem
      let destination' := eval env destination
      let source' := eval env source
      let count' := eval env count
      { source := Expr.memcpyMemory mem'.source destination'.source source'.source count'.source
        exec := ArrayValue.memcpy mem'.exec destination'.exec source'.exec count'.exec }
  | _, _, env, .bool, Expr.bvUlt _ lhs rhs =>
      let lhs' := eval env lhs
      let rhs' := eval env rhs
      { source := Expr.bvUlt _ lhs'.source rhs'.source, exec := lhs'.exec.ult rhs'.exec }
  | _, _, env, .bool, Expr.bvUle _ lhs rhs =>
      let lhs' := eval env lhs
      let rhs' := eval env rhs
      { source := Expr.bvUle _ lhs'.source rhs'.source, exec := lhs'.exec.ule rhs'.exec }
  | _, _, env, .bool, Expr.bvSlt _ lhs rhs =>
      let lhs' := eval env lhs
      let rhs' := eval env rhs
      { source := Expr.bvSlt _ lhs'.source rhs'.source, exec := lhs'.exec.slt rhs'.exec }
  | _, _, env, .bool, Expr.bvSle _ lhs rhs =>
      let lhs' := eval env lhs
      let rhs' := eval env rhs
      { source := Expr.bvSle _ lhs'.source rhs'.source, exec := lhs'.exec.sle rhs'.exec }
  | _, _, env, .bool, Expr.eqBool lhs rhs =>
      let lhs' := eval env lhs
      let rhs' := eval env rhs
      { source := Expr.eqBool lhs'.source rhs'.source, exec := lhs'.exec == rhs'.exec }
  | _, _, env, .bool, Expr.eqBv _ lhs rhs =>
      let lhs' := eval env lhs
      let rhs' := eval env rhs
      { source := Expr.eqBv _ lhs'.source rhs'.source, exec := lhs'.exec == rhs'.exec }
  | _, _, env, _, Expr.letPar bindings body =>
      let bindingsEnv := evalBindings env bindings
      let body' := eval bindingsEnv body
      { source := body'.source, exec := body'.exec }

/-- Fast evaluation of parallel bindings. Every RHS is evaluated in the old
environment; every retained source stays in the fixed source context `Γsrc`. -/
def evalBindings : {Γsrc Γcur Γout : Ctx} → FastEnv Γsrc Γcur → Bindings Γcur Γout → FastEnv Γsrc Γout
  | _, _, _, env, Bindings.nil => env
  | _, _, _, env, Bindings.cons _ _ rhs rest =>
      let restEnv := evalBindings env rest
      let rhsValue := eval env rhs
      FastEnv.extend rhsValue restEnv

end

mutual

/-- Executable fast evaluation agrees with the old reference evaluator after
projecting the fast environment. This theorem is the one-step expression-level
bridge; it is proved about the code above, which itself never calls `toEnv`. -/
theorem eval_exec_sound {Γsrc Γcur : Ctx} (env : FastEnv Γsrc Γcur) :
    {s : TermSort} → (e : Expr Γcur s) →
    DenoteEq (FastVal.denote (eval env e)) (_root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) e)
  | _, Expr.var x => by
      exact DenoteEq.of_eq (FastEnv.lookup_toEnv env x).symm
  | _, Expr.boolLit _ => rfl
  | _, Expr.bvLit _ _ => rfl
  | _, Expr.constArray _ _ value => by
      intro key
      have hvalue : (eval env value).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) value := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env value)
      change ArrayValue.select (ArrayValue.const (eval env value).exec) key =
        _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) value
      simp [ArrayValue.select_const, hvalue]
  | _, Expr.boolNot p => by
      have hp : (eval env p).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) p := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env p)
      simp [eval, FastVal.denote, FastDenote.denote, _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hp]
  | _, Expr.boolAnd p q => by
      have hp : (eval env p).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) p := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env p)
      have hq : (eval env q).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) q := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env q)
      simp [eval, FastVal.denote, FastDenote.denote, _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hp, hq]
  | _, Expr.boolOr p q => by
      have hp : (eval env p).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) p := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env p)
      have hq : (eval env q).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) q := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env q)
      simp [eval, FastVal.denote, FastDenote.denote, _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hp, hq]
  | _, Expr.ite c t e => by
      have hc : (eval env c).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) c := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env c)
      by_cases hcond : (eval env c).exec = true
      · have hold : _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) c = true := by
          rw [← hc]
          exact hcond
        simp [eval, _root_.Ghot.QfAbv.Eval.eval, hcond, hold, eval_exec_sound env t]
      · have hfast : (eval env c).exec = false := by
          cases h : (eval env c).exec <;> simp [h] at hcond ⊢
        have hold : _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) c = false := by
          rw [← hc]
          exact hfast
        simp [eval, _root_.Ghot.QfAbv.Eval.eval, hfast, hold, eval_exec_sound env e]
  | _, Expr.bvBin op w a b => by
      have ha : (eval env a).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) a := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env a)
      have hb : (eval env b).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) b := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env b)
      cases op <;>
        simp [eval, FastVal.denote, FastDenote.denote, _root_.Ghot.QfAbv.Eval.eval,
          BvBinOp.apply, _root_.Ghot.QfAbv.Eval.BvBinOp.apply, DenoteEq, ha, hb]
  | _, Expr.bvNot _ e => by
      have he : (eval env e).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) e := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env e)
      simp [eval, FastVal.denote, FastDenote.denote, _root_.Ghot.QfAbv.Eval.eval, DenoteEq, he]
  | _, Expr.zeroExt _ _ e => by
      have he : (eval env e).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) e := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env e)
      simp [eval, FastVal.denote, FastDenote.denote, _root_.Ghot.QfAbv.Eval.eval, DenoteEq, he]
  | _, Expr.signExt _ _ e => by
      have he : (eval env e).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) e := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env e)
      simp [eval, FastVal.denote, FastDenote.denote, _root_.Ghot.QfAbv.Eval.eval, DenoteEq, he]
  | _, Expr.extract _ e => by
      have he : (eval env e).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) e := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env e)
      simp [eval, FastVal.denote, FastDenote.denote, _root_.Ghot.QfAbv.Eval.eval, DenoteEq, he]
      rfl
  | _, Expr.concat _ _ l r => by
      have hl : (eval env l).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) l := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env l)
      have hr : (eval env r).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) r := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env r)
      simp [eval, FastVal.denote, FastDenote.denote, _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hl, hr]
  | _, Expr.select _ _ mem key => by
      have hmem : ArrayValue.denote (eval env mem).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) mem := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env mem)
      have hkey : (eval env key).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) key := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env key)
      change ArrayValue.denote (eval env mem).exec (eval env key).exec =
        _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) mem
          (_root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) key)
      rw [hkey, hmem]
  | _, Expr.store _ _ mem key value => by
      intro query
      have hmem : ArrayValue.denote (eval env mem).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) mem := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env mem)
      have hkey : (eval env key).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) key := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env key)
      have hvalue : (eval env value).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) value := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env value)
      change ArrayValue.denote (ArrayValue.store (eval env mem).exec (eval env key).exec (eval env value).exec) query =
        (if query = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) key then
          _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) value
         else _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) mem query)
      rw [ArrayValue.denote_store_apply, hkey, hvalue, hmem]
  | _, Expr.memcpyMemory mem destination source count => by
      intro query
      have hmem : ArrayValue.denote (eval env mem).exec =
          _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) mem := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_exec_sound env mem)
      have hdestination : (eval env destination).exec =
          _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) destination := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_exec_sound env destination)
      have hsource : (eval env source).exec =
          _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_exec_sound env source)
      have hcount : (eval env count).exec =
          _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) count := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_exec_sound env count)
      change ArrayValue.denote
          (ArrayValue.memcpy (eval env mem).exec (eval env destination).exec
            (eval env source).exec (eval env count).exec) query =
        _root_.Ghot.QfAbv.Eval.memcpyMemory
          (_root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) mem)
          (_root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) destination)
          (_root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) source)
          (_root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) count) query
      rw [ArrayValue.denote_memcpy_apply, hdestination, hsource, hcount, hmem]
      rfl
  | _, Expr.bvUlt _ lhs rhs => by
      have hl : (eval env lhs).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) lhs := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env lhs)
      have hr : (eval env rhs).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) rhs := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env rhs)
      simp [eval, FastVal.denote, FastDenote.denote, _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hl, hr]
  | _, Expr.bvUle _ lhs rhs => by
      have hl : (eval env lhs).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) lhs := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env lhs)
      have hr : (eval env rhs).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) rhs := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env rhs)
      simp [eval, FastVal.denote, FastDenote.denote, _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hl, hr]
  | _, Expr.bvSlt _ lhs rhs => by
      have hl : (eval env lhs).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) lhs := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env lhs)
      have hr : (eval env rhs).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) rhs := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env rhs)
      simp [eval, FastVal.denote, FastDenote.denote, _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hl, hr]
  | _, Expr.bvSle _ lhs rhs => by
      have hl : (eval env lhs).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) lhs := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env lhs)
      have hr : (eval env rhs).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) rhs := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env rhs)
      simp [eval, FastVal.denote, FastDenote.denote, _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hl, hr]
  | _, Expr.eqBool lhs rhs => by
      have hl : (eval env lhs).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) lhs := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env lhs)
      have hr : (eval env rhs).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) rhs := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env rhs)
      simp [eval, FastVal.denote, FastDenote.denote, _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hl, hr]
  | _, Expr.eqBv _ lhs rhs => by
      have hl : (eval env lhs).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) lhs := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env lhs)
      have hr : (eval env rhs).exec = _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) rhs := by
        simpa [FastVal.denote, FastDenote.denote] using DenoteEq.to_eq (eval_exec_sound env rhs)
      simp [eval, FastVal.denote, FastDenote.denote, _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hl, hr]
  | _, Expr.letPar bindings body => by
      have hbindings := evalBindings_toEnv env bindings
      have hbody := eval_exec_sound (evalBindings env bindings) body
      simpa [eval, _root_.Ghot.QfAbv.Eval.eval, hbindings] using hbody

/-- Fast binding evaluation projects to old reference binding evaluation. -/
theorem evalBindings_toEnv {Γsrc Γcur Γout : Ctx} (env : FastEnv Γsrc Γcur) :
    (bindings : Bindings Γcur Γout) →
    FastEnv.toEnv (evalBindings env bindings) =
      _root_.Ghot.QfAbv.Eval.evalBindings (FastEnv.toEnv env) bindings
  | Bindings.nil => rfl
  | Bindings.cons _ _ rhs rest => by
      have hrest := evalBindings_toEnv env rest
      have hrhs := DenoteEq.to_eq (eval_exec_sound env rhs)
      simp [evalBindings, _root_.Ghot.QfAbv.Eval.evalBindings, hrest, hrhs]

end

mutual

/-- Fast evaluation preserves source/provenance soundness: the retained source
expression denotes the executable value under the fixed source environment. -/
theorem eval_source_sound {Γsrc Γcur : Ctx} {s : TermSort} (srcEnv : Env Γsrc)
    (env : FastEnv Γsrc Γcur) (henv : FastEnv.Sound srcEnv env) :
    (e : Expr Γcur s) → FastVal.Sound srcEnv (eval env e)
  | Expr.var x => henv x
  | Expr.boolLit _ => rfl
  | Expr.bvLit _ _ => rfl
  | Expr.constArray _ _ value => by
      intro key
      have hvalue : (eval env value).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env value).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv value)
      change ArrayValue.select (ArrayValue.const (eval env value).exec) key =
        _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env value).source
      simp [ArrayValue.select_const, hvalue]
  | Expr.boolNot p => by
      have hp : (eval env p).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env p).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv p)
      simp [eval, FastVal.Sound, FastVal.denote, FastDenote.denote,
        _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hp]
  | Expr.boolAnd p q => by
      have hp : (eval env p).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env p).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv p)
      have hq : (eval env q).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env q).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv q)
      simp [eval, FastVal.Sound, FastVal.denote, FastDenote.denote,
        _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hp, hq]
  | Expr.boolOr p q => by
      have hp : (eval env p).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env p).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv p)
      have hq : (eval env q).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env q).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv q)
      simp [eval, FastVal.Sound, FastVal.denote, FastDenote.denote,
        _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hp, hq]
  | Expr.ite c t e => by
      by_cases hcond : (eval env c).exec = true
      · simp [eval, hcond, eval_source_sound srcEnv env henv t]
      · have hfast : (eval env c).exec = false := by
          cases h : (eval env c).exec <;> simp [h] at hcond ⊢
        simp [eval, hfast, eval_source_sound srcEnv env henv e]
  | Expr.bvBin op w a b => by
      have ha : (eval env a).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env a).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv a)
      have hb : (eval env b).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env b).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv b)
      cases op <;>
        simp [eval, FastVal.Sound, FastVal.denote, FastDenote.denote,
          _root_.Ghot.QfAbv.Eval.eval, BvBinOp.apply,
          _root_.Ghot.QfAbv.Eval.BvBinOp.apply, DenoteEq, ha, hb]
  | Expr.bvNot _ e => by
      have he : (eval env e).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env e).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv e)
      simp [eval, FastVal.Sound, FastVal.denote, FastDenote.denote,
        _root_.Ghot.QfAbv.Eval.eval, DenoteEq, he]
  | Expr.zeroExt _ _ e => by
      have he : (eval env e).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env e).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv e)
      simp [eval, FastVal.Sound, FastVal.denote, FastDenote.denote,
        _root_.Ghot.QfAbv.Eval.eval, DenoteEq, he]
  | Expr.signExt _ _ e => by
      have he : (eval env e).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env e).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv e)
      simp [eval, FastVal.Sound, FastVal.denote, FastDenote.denote,
        _root_.Ghot.QfAbv.Eval.eval, DenoteEq, he]
  | Expr.extract _ e => by
      have he : (eval env e).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env e).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv e)
      simp [eval, FastVal.Sound, FastVal.denote, FastDenote.denote,
        _root_.Ghot.QfAbv.Eval.eval, DenoteEq, he]
      rfl
  | Expr.concat _ _ l r => by
      have hl : (eval env l).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env l).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv l)
      have hr : (eval env r).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env r).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv r)
      simp [eval, FastVal.Sound, FastVal.denote, FastDenote.denote,
        _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hl, hr]
  | Expr.select _ _ mem key => by
      have hmem : ArrayValue.denote (eval env mem).exec =
          _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env mem).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv mem)
      have hkey : (eval env key).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env key).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv key)
      change ArrayValue.denote (eval env mem).exec (eval env key).exec =
        _root_.Ghot.QfAbv.Eval.eval srcEnv
          (Simplify.select _ _ (eval env mem).source (eval env key).source)
      rw [Simplify.select_sound]
      rw [hkey, hmem]
      rfl
  | Expr.store _ _ mem key value => by
      intro query
      have hmem : ArrayValue.denote (eval env mem).exec =
          _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env mem).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv mem)
      have hkey : (eval env key).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env key).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv key)
      have hvalue : (eval env value).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env value).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv value)
      change ArrayValue.denote (ArrayValue.store (eval env mem).exec (eval env key).exec (eval env value).exec) query =
        _root_.Ghot.QfAbv.Eval.eval srcEnv
          (Simplify.store _ _ (eval env mem).source (eval env key).source (eval env value).source) query
      rw [Simplify.store_sound]
      rw [ArrayValue.denote_store_apply, hkey, hvalue, hmem]
      rfl
  | Expr.memcpyMemory mem destination source count => by
      intro query
      have hmem : ArrayValue.denote (eval env mem).exec =
          _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env mem).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv mem)
      have hdestination : (eval env destination).exec =
          _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env destination).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv destination)
      have hsource : (eval env source).exec =
          _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env source).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv source)
      have hcount : (eval env count).exec =
          _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env count).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv count)
      change ArrayValue.denote
          (ArrayValue.memcpy (eval env mem).exec (eval env destination).exec
            (eval env source).exec (eval env count).exec) query =
        _root_.Ghot.QfAbv.Eval.eval srcEnv
          (Expr.memcpyMemory (eval env mem).source (eval env destination).source
            (eval env source).source (eval env count).source) query
      rw [ArrayValue.denote_memcpy_apply, hdestination, hsource, hcount, hmem]
      rfl
  | Expr.bvUlt _ lhs rhs => by
      have hl : (eval env lhs).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env lhs).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv lhs)
      have hr : (eval env rhs).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env rhs).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv rhs)
      simp [eval, FastVal.Sound, FastVal.denote, FastDenote.denote,
        _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hl, hr]
  | Expr.bvUle _ lhs rhs => by
      have hl : (eval env lhs).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env lhs).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv lhs)
      have hr : (eval env rhs).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env rhs).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv rhs)
      simp [eval, FastVal.Sound, FastVal.denote, FastDenote.denote,
        _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hl, hr]
  | Expr.bvSlt _ lhs rhs => by
      have hl : (eval env lhs).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env lhs).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv lhs)
      have hr : (eval env rhs).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env rhs).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv rhs)
      simp [eval, FastVal.Sound, FastVal.denote, FastDenote.denote,
        _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hl, hr]
  | Expr.bvSle _ lhs rhs => by
      have hl : (eval env lhs).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env lhs).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv lhs)
      have hr : (eval env rhs).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env rhs).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv rhs)
      simp [eval, FastVal.Sound, FastVal.denote, FastDenote.denote,
        _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hl, hr]
  | Expr.eqBool lhs rhs => by
      have hl : (eval env lhs).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env lhs).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv lhs)
      have hr : (eval env rhs).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env rhs).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv rhs)
      simp [eval, FastVal.Sound, FastVal.denote, FastDenote.denote,
        _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hl, hr]
  | Expr.eqBv _ lhs rhs => by
      have hl : (eval env lhs).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env lhs).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv lhs)
      have hr : (eval env rhs).exec = _root_.Ghot.QfAbv.Eval.eval srcEnv (eval env rhs).source := by
        simpa [FastVal.denote, FastDenote.denote] using
          DenoteEq.to_eq (eval_source_sound srcEnv env henv rhs)
      simp [eval, FastVal.Sound, FastVal.denote, FastDenote.denote,
        _root_.Ghot.QfAbv.Eval.eval, DenoteEq, hl, hr]
  | Expr.letPar bindings body => by
      have hbindings : FastEnv.Sound srcEnv (evalBindings env bindings) :=
        evalBindings_source_sound srcEnv env henv bindings
      exact eval_source_sound srcEnv (evalBindings env bindings) hbindings body

/-- Fast binding evaluation preserves source/provenance soundness. -/
theorem evalBindings_source_sound {Γsrc Γcur Γout : Ctx} (srcEnv : Env Γsrc)
    (env : FastEnv Γsrc Γcur) (henv : FastEnv.Sound srcEnv env) :
    (bindings : Bindings Γcur Γout) → FastEnv.Sound srcEnv (evalBindings env bindings)
  | Bindings.nil => henv
  | Bindings.cons name sort rhs rest => by
      have hrest : FastEnv.Sound srcEnv (evalBindings env rest) :=
        evalBindings_source_sound srcEnv env henv rest
      have hrhs := eval_source_sound srcEnv env henv rhs
      exact FastEnv.extend_sound (d := { name := name, sort := sort })
        (value := eval env rhs) (env := evalBindings env rest) hrhs hrest

end

@[inline] def evalBool {Γsrc Γcur : Ctx} (env : FastEnv Γsrc Γcur)
    (e : Expr Γcur .bool) : Bool :=
  (eval env e).exec

/-- Fast evaluation of simultaneous state updates. RHSs are all evaluated in
the old current environment, and their source expressions stay in `Γsrc`. -/
def evalUpdate {Γsrc Γold Γout : Ctx} (env : FastEnv Γsrc Γold) :
    StateUpdate Γold Γout → FastEnv Γsrc Γout
  | .nil => FastEnv.nil
  | .cons rhs rest =>
      let restEnv := evalUpdate env rest
      let rhsValue := eval env rhs
      FastEnv.extend rhsValue restEnv

/-- Fast update evaluation projects to ordinary `StateUpdate.eval`. -/
theorem evalUpdate_toEnv {Γsrc Γold Γout : Ctx} (env : FastEnv Γsrc Γold) :
    (update : StateUpdate Γold Γout) →
    FastEnv.toEnv (evalUpdate env update) = StateUpdate.eval (FastEnv.toEnv env) update
  | .nil => rfl
  | .cons rhs rest => by
      have hrest := evalUpdate_toEnv env rest
      have hrhs : FastVal.denote (eval env rhs) =
          _root_.Ghot.QfAbv.Eval.eval (FastEnv.toEnv env) rhs := by
        exact DenoteEq.to_eq (eval_exec_sound env rhs)
      simp [evalUpdate, StateUpdate.eval, hrest, hrhs]

/-- Fast update evaluation preserves retained-source soundness. -/
theorem evalUpdate_source_sound {Γsrc Γold Γout : Ctx} (srcEnv : Env Γsrc)
    (env : FastEnv Γsrc Γold) (henv : FastEnv.Sound srcEnv env) :
    (update : StateUpdate Γold Γout) → FastEnv.Sound srcEnv (evalUpdate env update)
  | .nil => fun x => nomatch x
  | .cons (d := d) rhs rest => by
      have hrest : FastEnv.Sound srcEnv (evalUpdate env rest) :=
        evalUpdate_source_sound srcEnv env henv rest
      have hrhs := eval_source_sound srcEnv env henv rhs
      exact FastEnv.extend_sound (d := d) (value := eval env rhs)
        (env := evalUpdate env rest) hrhs hrest

end Eval

end Fast

end QfAbv
end Ghot
