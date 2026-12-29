module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Reflection
import Mathlib.Tactic.Linarith

/-! A second cut past the measured tip gives a positive projection
weight all the way to the end of the tip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open scoped Topology

open Radial (bend split)

variable {a u r c d σ : ℝ} {p q : ℝ → ℝ}

theorem sine_reach (ha : 0 ≤ a) (hau : 3*a/2 ≤ u) (hu : u ≤ π/2)
    {θ : ℝ} (hθ : θ ∈ Icc 0 a) : sin θ ≤ 2*sin (u-θ) := by
  have h₁ := sin_le_sin_of_le_of_le_pi_div_two
    (neg_nonpos.mpr (half_pos pi_pos).le |>.trans hθ.1)
    (show a ≤ π/2 by linarith only [ha,hau,hu]) hθ.2
  have h₂ := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ a/2 by linarith only [ha,pi_pos])
    (show u-θ ≤ π/2 by linarith only [hθ.1,hu])
    (by linarith only [hθ.2,hau])
  have h₃ := sin_nonneg_of_nonneg_of_le_pi (div_nonneg ha zero_le_two)
    (by linarith only [ha,hau,hu])
  have h₄ : sin a = 2*sin (a/2)*cos (a/2) := by
    rw [← sin_two_mul,mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  linarith only [h₁,h₂,h₄,mul_le_of_le_one_right h₃ (cos_le_one (a/2))]

theorem spread (ha : 0 ≤ a) (hau : 3*a/2 ≤ u) (hu : u ≤ π/2)
    (hp : IntegrableOn p (Icc 0 u)) (hn : ∀ θ ∈ Icc 0 u, 0 ≤ p θ) :
    (∫ θ in (0:ℝ)..a, sin θ * p θ) ≤ 2*bend p u := by
  have ha' : a ≤ u := by linarith only [ha,hau]
  have hu' := ha.trans ha'
  have h₁ : IntervalIntegrable (fun θ => sin θ * p θ) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
      ((hp.mono_set (Icc_subset_Icc_right ha')).continuousOn_mul
        continuous_sin.continuousOn isCompact_Icc)
  have h₂ : IntervalIntegrable (fun θ => 2*(sin (u-θ) * p θ)) volume 0 u :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hu').mpr
      (hp.continuousOn_mul (g := fun θ => sin (u-θ)) (by fun_prop)
        isCompact_Icc)).const_mul _
  rw [bend,← intervalIntegral.integral_const_mul]
  apply le_trans _ (intervalIntegral.integral_mono_interval le_rfl ha ha' _ h₂)
  · refine intervalIntegral.integral_mono_on ha h₁ (h₂.mono_set ?_) ?_
    · rw [uIcc_of_le ha,uIcc_of_le hu']
      exact Icc_subset_Icc_right ha'
    · intro θ hθ
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (sine_reach ha hau hu hθ)
        (hn θ (Icc_subset_Icc_right ha' hθ))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact mul_nonneg zero_le_two (mul_nonneg
      (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.2) (by linarith only [hθ.1,hu,hu']))
      (hn θ (Ioc_subset_Icc_self hθ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
