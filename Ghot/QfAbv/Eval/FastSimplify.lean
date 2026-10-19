import Ghot.QfAbv.Eval

namespace Ghot
namespace QfAbv
namespace Fast
namespace Simplify

/-- Recognize a concrete bit-vector literal source term. -/
def concreteBv? : Expr Γ (.bv w) → Option (BitVec w)
  | Expr.bvLit _ v => some (BitVec.ofNat w v)
  | _ => none

theorem concreteBv?_sound {Γ : Ctx} (env : Env Γ) {w : Nat}
    {e : Expr Γ (.bv w)} {value : BitVec w} :
    concreteBv? e = some value → _root_.Ghot.QfAbv.Eval.eval env e = value := by
  cases e <;> intro h <;> simp [concreteBv?] at h
  · cases h
    rfl

/-- Concrete-key store source normalizer. -/
def store (iw vw : Nat) (mem : Expr Γ (.array iw vw))
    (key : Expr Γ (.bv iw)) (value : Expr Γ (.bv vw)) : Expr Γ (.array iw vw) :=
  match mem with
  | Expr.store _ _ base oldKey _ =>
      match concreteBv? oldKey, concreteBv? key with
      | some oldConcrete, some newConcrete =>
          if oldConcrete = newConcrete then
            Expr.store iw vw base key value
          else
            Expr.store iw vw mem key value
      | _, _ => Expr.store iw vw mem key value
  | _ => Expr.store iw vw mem key value

/-- Concrete-key select source normalizer. -/
def select (iw vw : Nat) (mem : Expr Γ (.array iw vw))
    (key : Expr Γ (.bv iw)) : Expr Γ (.bv vw) :=
  match mem with
  | Expr.constArray _ _ default => default
  | Expr.store _ _ base oldKey storedValue =>
      match concreteBv? oldKey, concreteBv? key with
      | some oldConcrete, some queryConcrete =>
          if oldConcrete = queryConcrete then
            storedValue
          else
            Expr.select iw vw base key
      | _, _ => Expr.select iw vw mem key
  | _ => Expr.select iw vw mem key

/-- Store normalization preserves reference-array denotation. -/
theorem store_sound {Γ : Ctx} (env : Env Γ) (iw vw : Nat)
    (mem : Expr Γ (.array iw vw)) (key : Expr Γ (.bv iw)) (value : Expr Γ (.bv vw)) :
    _root_.Ghot.QfAbv.Eval.eval env (store iw vw mem key value) =
      _root_.Ghot.QfAbv.Eval.eval env (Expr.store iw vw mem key value) := by
  cases mem with
  | store _ _ base oldKey oldValue =>
      simp [store]
      cases hold : concreteBv? oldKey with
      | none => simp
      | some oldConcrete =>
          cases hnew : concreteBv? key with
          | none => simp
          | some newConcrete =>
              have holdSound := concreteBv?_sound env (e := oldKey) hold
              have hnewSound := concreteBv?_sound env (e := key) hnew
              by_cases hsame : oldConcrete = newConcrete
              · have hkeyEq : _root_.Ghot.QfAbv.Eval.eval env oldKey =
                    _root_.Ghot.QfAbv.Eval.eval env key := by
                    rw [holdSound, hnewSound, hsame]
                simp [hsame]
                funext query
                by_cases hq : query = _root_.Ghot.QfAbv.Eval.eval env key
                · simp [_root_.Ghot.QfAbv.Eval.eval, _root_.Ghot.QfAbv.Eval.memStore,
                    hq]
                · have hqOld : query ≠ _root_.Ghot.QfAbv.Eval.eval env oldKey := by
                    intro hqueryOld
                    apply hq
                    rw [← hkeyEq]
                    exact hqueryOld
                  simp [_root_.Ghot.QfAbv.Eval.eval, _root_.Ghot.QfAbv.Eval.memStore,
                    hq, hqOld]
              · simp [hsame]
  | _ => simp [store]

/-- Select normalization preserves reference bit-vector denotation. -/
theorem select_sound {Γ : Ctx} (env : Env Γ) (iw vw : Nat)
    (mem : Expr Γ (.array iw vw)) (key : Expr Γ (.bv iw)) :
    _root_.Ghot.QfAbv.Eval.eval env (select iw vw mem key) =
      _root_.Ghot.QfAbv.Eval.eval env (Expr.select iw vw mem key) := by
  cases mem with
  | constArray _ _ default =>
      change _root_.Ghot.QfAbv.Eval.eval env default =
        _root_.Ghot.QfAbv.Eval.memConst (_root_.Ghot.QfAbv.Eval.eval env default)
          (_root_.Ghot.QfAbv.Eval.eval env key)
      rfl
  | store _ _ base oldKey storedValue =>
      simp [select]
      cases hold : concreteBv? oldKey with
      | none => simp
      | some oldConcrete =>
          cases hquery : concreteBv? key with
          | none => simp
          | some queryConcrete =>
              have holdSound := concreteBv?_sound env (e := oldKey) hold
              have hquerySound := concreteBv?_sound env (e := key) hquery
              by_cases hsame : oldConcrete = queryConcrete
              · have hkeyEq : _root_.Ghot.QfAbv.Eval.eval env oldKey =
                    _root_.Ghot.QfAbv.Eval.eval env key := by
                    rw [holdSound, hquerySound, hsame]
                simp [hsame, _root_.Ghot.QfAbv.Eval.eval, _root_.Ghot.QfAbv.Eval.memLoad,
                  _root_.Ghot.QfAbv.Eval.memStore, hkeyEq]
              · have hne : _root_.Ghot.QfAbv.Eval.eval env key ≠
                    _root_.Ghot.QfAbv.Eval.eval env oldKey := by
                    intro heq
                    rw [holdSound, hquerySound] at heq
                    exact hsame heq.symm
                simp [hsame, _root_.Ghot.QfAbv.Eval.eval,
                  _root_.Ghot.QfAbv.Eval.memLoad, _root_.Ghot.QfAbv.Eval.memStore,
                  hne]
  | _ => simp [select]

end Simplify
end Fast
end QfAbv
end Ghot
