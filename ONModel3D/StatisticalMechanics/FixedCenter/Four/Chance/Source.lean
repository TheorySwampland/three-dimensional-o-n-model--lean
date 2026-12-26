module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance.Exponential

/-! The two forced endpoints increase the source by at most twice
the largest summand. The upper bound no longer involves the endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance

open Finset Moderate
variable {T : Type} [Fintype T] [DecidableEq T] {p h t D L : ℝ}

omit [DecidableEq T] in
theorem source_sum (h t : ℝ) (d : T → ℝ) (ω : T → Bool) :
    (∑ k, source h t ω k * d k) = h * (∑ k, d k) + t * ∑ k ∈ selected ω, d k := by
  simp only [source, selected, sum_filter, add_mul, sum_add_distrib, ite_mul, zero_mul, mul_sum,
    mul_ite, mul_zero]

omit [DecidableEq T] in
theorem excess_nonneg (h t L D : ℝ) (d : T → ℝ) (ω : T → Bool) :
    0 ≤ excess h t L D d ω := le_max_right _ _

theorem add_endpoint (hD : 0 ≤ D) (d : T → ℝ) (hu : ∀ k, d k ≤ D) (ω : T → Bool) (i : T) :
    (∑ k ∈ selected (force ω i), d k) ≤ (∑ k ∈ selected ω, d k) + D := by
  rw [selected_force]
  by_cases hi : i ∈ selected ω
  · rw [insert_eq_of_mem hi]
    exact le_add_of_nonneg_right hD
  · rw [sum_insert hi, add_comm]
    exact add_le_add le_rfl (hu i)

theorem excess_both (ht : 0 ≤ t) (hD : 0 ≤ D) (d : T → ℝ) (hu : ∀ k, d k ≤ D)
    (ω : T → Bool) (i j : T) :
    excess h t L D d (both ω i j) ≤ excess h t (L-2) D d ω := by
  rw [excess, excess, source_sum, source_sum, both]
  refine max_le_max ?_ le_rfl
  linarith only [mul_le_mul_of_nonneg_left (add_endpoint hD d hu ω i) ht,
    mul_le_mul_of_nonneg_left (add_endpoint hD d hu (force ω i) j) ht]

def fluctuation (p : ℝ) (d : T → ℝ) (ω : T → Bool) :=
  (∑ k ∈ selected ω, d k) - 2*p * ∑ k, d k

theorem exp_fluctuation (hp : 0 ≤ p) (hp₁ : p ≤ 1) (d : T → ℝ) (hd : ∀ k, 0 ≤ d k)
    (hu : ∀ k, d k ≤ 1) :
    (∑ ω, coin p ω * Real.exp (fluctuation p d ω)) ≤ 1 := by
  simp only [fluctuation, Real.exp_sub, ← mul_div_assoc, ← sum_div]
  exact (div_le_one (Real.exp_pos _)).mpr (mgf hp hp₁ d hd hu)

omit [DecidableEq T] in
theorem scale_excess (ht : 0 ≤ t) (he : h = p*t) (hD : 0 < D)
    (d : T → ℝ) (ω : T → Bool) :
    excess h t (L-2) D d ω =
      t*D * max (fluctuation p (fun k => d k / D) ω + 2 - L) 0 := by
  rw [excess, source_sum, mul_max_of_nonneg _ _ (mul_nonneg ht hD.le), mul_zero]
  congr 1
  rw [fluctuation, ← sum_div, ← sum_div, he]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance
end
