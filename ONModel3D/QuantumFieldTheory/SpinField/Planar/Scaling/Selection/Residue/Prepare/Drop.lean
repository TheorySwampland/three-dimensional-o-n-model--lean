module

public import UniqueCFT.Analysis.Rigidity.CenterParameter
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Multiplicity falls on a centered polynomial face after
translating to any real slope. Only the restriction of the
analytic germ to the vertical line is prescribed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter Polynomial UniqueCFT.Rigidity
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {m : ℕ}

def face (b : Fin m → ℝ) (u : ℝ) : ℝ[X] :=
  (∑ i, C (b i) * X^i.val) + C u * X^(m+1)

theorem face_eval (b : Fin m → ℝ) (u t : ℝ) :
    (face b u).eval t = (∑ i, t^i.val * b i) + t^(m+1) * u := by
  simp only [face,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_finsetSum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _) (mul_comm _ _)

theorem face_coeff (b : Fin m → ℝ) (u : ℝ) (i : Fin m) : (face b u).coeff i.val = b i := by
  rw [face,coeff_add,finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [coeff_C_mul_X_pow,coeff_C_mul_X_pow,ite_eq_left rfl,ite_eq_right (by omega),add_zero]
  · intro j _ hj
    rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

theorem face_derivative (b : Fin m → ℝ) {u : ℝ} (hu : u ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    (derivative^[m] (face b u)).eval c ≠ 0 := by
  have hd : derivative^[m] (∑ i, C (b i) * X^i.val) = 0 := by
    rw [iterate_derivative_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,
      Nat.descFactorial_eq_zero_iff_lt.mpr i.isLt,Nat.cast_zero,map_zero,zero_mul,mul_zero]
  have hp (p q : ℝ[X]) : derivative^[m] (p+q) = derivative^[m] p + derivative^[m] q := by
    simp only [← pow_apply_eq_iterate,map_add]
  rw [face,hp,hd,zero_add,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,
    Nat.add_sub_cancel_left,pow_one,eval_mul,eval_mul,eval_C,eval_C,eval_X]
  exact mul_ne_zero hu (mul_ne_zero (Nat.cast_ne_zero.mpr
    ((not_iff_not.mpr Nat.descFactorial_eq_zero_iff_lt).mpr (by omega))) hc)

theorem face_jet (hf : AnalyticAt ℝ f (0,0)) (P : ℝ[X]) (c : ℝ)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = P.eval (c+t)) (k : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Hadamard.jet f k (0,t) = (derivative^[k] P).eval (c+t) := by
  have hv : Tendsto (fun t : ℝ => ((0:E),t)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  induction k with
  | zero => exact he
  | succ k ih =>
    filter_upwards [hv.eventually hf.eventually_analyticAt,eventually_eventually_nhds.mpr ih]
      with t ht hh
    rw [Function.iterate_succ_apply']
    exact (Hadamard.vertical (Hadamard.analytic_jet ht k)).unique
      ((((derivative^[k] P).hasDerivAt (c+t)).comp_const_add c t).congr_of_eventuallyEq hh)

theorem drop (hf : AnalyticAt ℝ f (0,0)) {b : Fin m → ℝ} {u c : ℝ}
    (hb : ∃ i, b i ≠ 0) (hu : u ≠ 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = (face b u).eval (c+t)) :
    ∃ j ≤ m, Hadamard.coeff f j 0 ≠ 0 := by
  have h (j : ℕ) : (j.factorial:ℝ) * Hadamard.coeff f j 0 =
      (derivative^[j] (face b u)).eval c := by
    simpa only [add_zero,Hadamard.jet_eq_factorial hf] using
      (face_jet hf _ _ he j).self_of_nhds
  by_cases hc : c = 0
  · obtain ⟨i,hi⟩ := hb
    refine ⟨i.val,i.isLt.le,right_ne_zero_of_mul (a := (i.val.factorial:ℝ)) ?_⟩
    rw [h,hc,← coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,face_coeff,nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr
      (not_iff_not.mpr Nat.descFactorial_eq_zero_iff_lt |>.mpr (lt_irrefl _))) hi
  exact ⟨m,le_rfl,right_ne_zero_of_mul ((h m).symm ▸ face_derivative b hu hc)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
