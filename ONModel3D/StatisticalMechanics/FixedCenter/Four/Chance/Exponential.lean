module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance.Flip

/-! The product generating function of independent indicators is
at most exp of twice the mean for weights between zero and one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance

open Finset Moderate
variable {T : Type} [Fintype T] [DecidableEq T] {p h t D L : ℝ}

theorem exp_unit {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) : Real.exp x ≤ 1 + 2*x := by
  have h := convexOn_exp.2 (Set.mem_univ (1:ℝ)) (Set.mem_univ (0:ℝ))
    hx (sub_nonneg.mpr hx₁) (by ring)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at h
  linarith only [h, mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hx]

theorem exp_product (p : ℝ) (d : T → ℝ) :
    (∑ ω, coin p ω * Real.exp (∑ k ∈ selected ω, d k)) =
      ∏ k, (p * Real.exp (d k) + (1-p)) := by
  have h := prod_univ_sum (fun _ : T => (univ : Finset Bool))
    (fun k b => (if b then p else 1-p) * Real.exp (if b then d k else 0))
  rw [Fintype.piFinset_univ] at h
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Real.exp_zero, mul_one] at h
  simp only [selected, sum_filter, coin, Real.exp_sum, ← prod_mul_distrib]
  exact h.symm

theorem mgf (hp : 0 ≤ p) (hp₁ : p ≤ 1) (d : T → ℝ)
    (hd : ∀ k, 0 ≤ d k) (hu : ∀ k, d k ≤ 1) :
    (∑ ω, coin p ω * Real.exp (∑ k ∈ selected ω, d k)) ≤ Real.exp (2*p * ∑ k, d k) := by
  rw [exp_product, mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun k _ => add_nonneg (mul_nonneg hp (Real.exp_pos _).le)
    (sub_nonneg.mpr hp₁)) ?_
  intro k _
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left (exp_unit (hd k) (hu k)) hp]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance
end
