module

public import ONModel3D.StatisticalMechanics.Cylinder.Block.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Source
import Mathlib.Tactic

/-! Divide the derivative by the square root of the smoothing length.
The normalized cube averages have fourth moment of order `k⁻⁴`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block

open MeasureTheory Finset Radial.Weight

variable {Ω X : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [AddCommGroup X] [Fintype X] {μ : Measure Ω} {p : Site →+ X}
  {L k n : ℕ} {B C : ℝ} {b : Ω → X → ℝ}

structure Decay (μ : Measure Ω) (p : Site →+ X) (L : ℕ) (b : Ω → X → ℝ) (C : ℝ) : Prop where
  continuous : Continuous b
  block : ∀ k : ℕ, 0 < k → k ≤ L → ∀ i : X,
    (∫ σ, (∑ x ∈ Typical.cube k, b σ (i + p x)) ^ 4 ∂μ) ≤ C * k^8
  top : (∫ σ, (∑ i, b σ i) ^ 4 ∂μ) ≤ C * Fintype.card X ^ 2

theorem Decay.coarse (hb : Decay μ p L b C) (hC : 0 ≤ C) : Source μ p L b C := by
  refine ⟨hb.continuous, ?_, hb.top⟩
  intro k hk hl i
  exact (hb.block k hk hl i).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hk) (by decide : 8 ≤ 10)) hC)

theorem Decay.smoothed (hb : Decay μ p L b C) (hk : 0 < k) (hl : k ≤ L) (i : X) :
    (∫ σ, smooth p k b σ i ^ 4 ∂μ) ≤ C / ((k : ℝ)^2)^2 := by
  simp only [smooth, Typical.cube_card, Nat.cast_pow, mul_pow]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hb.block k hk hl i) (by positivity)).trans_eq ?_
  field_simp

theorem Fourth.decay {m f : Ω → X → ℝ} (hB : Fourth μ p L n m f B)
    (hn : 0 < n) (hc : Continuous fun σ i => m σ i * f σ i) (hC : 0 ≤ C) (hBC : B ≤ C) :
    Decay μ p L (fun σ i => (√n)⁻¹ * (m σ i * f σ i)) C := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h4 : (√n)⁻¹ ^ 4 = ((n:ℝ)^2)⁻¹ := by
    rw [inv_pow, show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  refine ⟨continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp hc), ?_, ?_⟩
  · intro k hk hl i
    simp only [← mul_sum, mul_pow, h4]
    rw [integral_const_mul, inv_mul_le_iff₀ (by positivity)]
    exact (hB.2.1 k hk hl i).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBC (by positivity)) (by positivity)).trans_eq (mul_comm _ _))
  · simp only [← mul_sum, mul_pow, h4]
    rw [integral_const_mul, inv_mul_le_iff₀ (by positivity)]
    exact hB.2.2.trans ((mul_le_mul_of_nonneg_right hBC (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn')))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block
end
