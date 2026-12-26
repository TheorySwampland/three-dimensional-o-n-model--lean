module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Average
import Mathlib.Tactic

/-! The cube and full-volume tests at their natural scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

namespace Weight

variable {Ω T : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [AddCommGroup T] [Fintype T]
  {μ : Measure Ω} {p : Site →+ T} {h C J : ℝ} {b : Ω → T → ℝ} {L k : ℕ}

structure Source (μ : Measure Ω) (p : Site →+ T) (L : ℕ) (b : Ω → T → ℝ) (C : ℝ) : Prop where
  continuous : Continuous b
  block : ∀ k : ℕ, 0 < k → k ≤ L → ∀ i : T,
    (∫ σ, (∑ x ∈ Typical.cube k, b σ (i + p x)) ^ 4 ∂μ) ≤ C * k^10
  top : (∫ σ, (∑ i, b σ i) ^ 4 ∂μ) ≤ C * Fintype.card T ^ 2

theorem Source.local_four (hb : Source μ p L b C) (hk : 0 < k) (hl : k ≤ L) (i : T) :
    (∫ σ, smooth p k b σ i ^ 4 ∂μ) ≤ C / (k : ℝ)^2 := by
  simp only [smooth, Typical.cube_card, Nat.cast_pow, mul_pow]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hb.block k hk hl i) (by positivity)).trans_eq ?_
  field_simp

theorem Source.total_four (hb : Source μ p L b C) (i : T) :
    (∫ σ, flat b σ i ^ 4 ∂μ) ≤ C / (Fintype.card T : ℝ)^2 := by
  simp only [flat, mul_pow]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb.top (by positivity)).trans_eq ?_
  field_simp

omit [MeasurableSpace Ω] [TopologicalSpace Ω] in
theorem flat_smooth (p : Site →+ T) (b : Ω → T → ℝ) (k : ℕ) (hk : 0 < k) :
    flat (smooth p k b) = flat b := by
  funext σ i
  have he (x : Site) : ∑ a, b σ (a+p x) = ∑ a, b σ a :=
    Equiv.sum_comp (Equiv.addRight (p x)) (b σ)
  have hc : 0 < ((Typical.cube k).card : ℝ) := by
    exact_mod_cast card_pos.mpr (Typical.cube_nonempty hk)
  simp only [flat, smooth, ← mul_sum]
  rw [sum_comm]
  simp only [he, sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc.ne']

variable [OpensMeasurableSpace Ω] [CompactSpace Ω] [IsFiniteMeasure μ]

theorem Frame.flat_le (F : Frame μ p h C J) (hb : Source μ p L b C) :
    |F.pair (flat b) 0| ≤ rate T C J := by
  have hv : 0 < (Fintype.card T : ℝ) := by positivity
  have hc : Continuous (flat b) := continuous_pi fun _ => continuous_const.mul
    (continuous_finsetSum _ fun i _ => (continuous_apply i).comp hb.continuous)
  have hu := F.tested (X := fun σ i => √h * F.U σ i) hv hc hb.total_four F.mass
  have he (σ : Ω) :
      ∑ i, flat b σ i * (√h * F.U σ i) = √h * ∑ i, flat b σ (i+0) * F.U σ i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [add_zero, mul_left_comm]

  simp only [he] at hu
  rw [integral_const_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    le_div_iff₀ (Real.sqrt_pos.mpr hv), mul_comm, ← mul_assoc] at hu
  have hd : 1 ≤ √(Fintype.card T : ℝ) * √h := by
    rw [← Real.sqrt_mul hv.le, mul_comm]
    exact Real.one_le_sqrt.mpr F.field
  exact (le_mul_of_one_le_left (abs_nonneg _) hd).trans hu

end Weight


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
