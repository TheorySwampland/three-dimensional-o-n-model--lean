module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-! # The trace of a cyclic product as a sum over paths -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Cycle

variable {I : Type*} [Fintype I]

private theorem sum_cons {k : ℕ} (g : (Fin (k+1) → I) → ℂ) :
    (∑ x, g x) = ∑ a : I, ∑ y : Fin k → I, g (Fin.cons a y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => I)).sum_comp g, Fintype.sum_prod_type]
  rfl

private def pathWeight {k : ℕ} (f : Fin (k+1) → Matrix I I ℂ) (a b : I)
    (x : Fin k → I) : ℂ :=
  ∏ t : Fin (k+1), f t ((Fin.cons (α := fun _ => I) a (Fin.snoc (α := fun _ => I) x b)) t.castSucc)
    ((Fin.cons (α := fun _ => I) a (Fin.snoc (α := fun _ => I) x b)) t.succ)

variable [DecidableEq I]

/-- An entry of the ordered matrix product is the sum over all intermediate vertices. -/
private theorem entry_ofFn {k : ℕ} (f : Fin (k+1) → Matrix I I ℂ) (a b : I) :
    (List.ofFn f).prod a b = ∑ x : Fin k → I, pathWeight f a b x := by
  induction k generalizing a b with
  | zero =>
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fintype.sum_unique, pathWeight, Fin.cons_succ, Fin.snoc_zero]
    rw [Fin.prod_univ_succ, Fintype.prod_empty, mul_one, Fin.castSucc_zero, Fin.cons_zero]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, sum_cons]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold pathWeight
    conv_rhs => rw [Fin.prod_univ_succ]
    rw [← Fin.cons_snoc_eq_snoc_cons c x b]
    simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_zero, Fin.cons_succ]

private theorem trace_ofFn {k : ℕ} (f : Fin (k+1) → Matrix I I ℂ) :
    Matrix.trace (List.ofFn f).prod =
      ∑ x : Fin (k+1) → I, ∏ t : Fin (k+1), f t (x t) ((Fin.snoc (α := fun _ => I) x (x 0)) t.succ) := by
  rw [Matrix.trace, sum_cons]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.diag_apply, entry_ofFn, pathWeight, Fin.cons_zero,
    Fin.cons_snoc_eq_snoc_cons, Fin.snoc_castSucc]

private def residueEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun t := t.val
  invFun t := ⟨t.val, t.val_lt⟩
  left_inv t := Fin.ext (ZMod.val_natCast_of_lt t.isLt)
  right_inv t := ZMod.natCast_zmod_val t

/-- The trace of one period is the sum of weights of all closed paths on the cycle. -/
theorem trace_word {n : ℕ} [NeZero n] (M : ZMod n → Matrix I I ℂ) :
    Matrix.trace (word M) = ∑ x : ZMod n → I, ∏ t, M t (x t) (x (t+1)) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    let e := residueEquiv (k+1)
    rw [word, trace_ofFn]
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl I)) _ _ fun x => ?_
    refine Fintype.prod_equiv e _ _ fun t => ?_
    change M (e t) (x t) ((Fin.snoc (α := fun _ => I) x (x 0)) t.succ) =
      M (e t) (x (e.symm (e t))) (x (e.symm (e t+1)))
    rw [e.symm_apply_apply]
    cases t using Fin.lastCases with
    | last =>
      have hwrap : e (Fin.last k) + 1 = e 0 := by
        change (k : ZMod (k+1)) + 1 = ((0 : ℕ) : ZMod (k+1))
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using ZMod.natCast_self (k+1)
      rw [hwrap, e.symm_apply_apply, Fin.succ_last, Fin.snoc_last]
    | cast t =>
      have hstep : e t.castSucc + 1 = e t.succ := by
        change (t.val : ZMod (k+1)) + 1 = (t.val+1 : ℕ)
        rw [Nat.cast_add, Nat.cast_one]
      rw [hstep, e.symm_apply_apply, ← Fin.castSucc_succ, Fin.snoc_castSucc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Cycle
end
