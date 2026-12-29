module

public import UniqueCFT.Geometry.ArcWork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Price the omitted force by the work beyond an arbitrary positive
cut angle using the exact half-angle tangent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Set UniqueCFT.Geometry

private theorem between {b x : ℝ} (hb : b < π) (hx : x ∈ Ioc 0 b) :
    x/2 ∈ Ioo (-(π/2)) (π/2) :=
  ⟨by linarith only [hx.1,pi_pos],by linarith only [hx.2,hb]⟩

theorem angular_tail (u : ArcTail) {a : ℝ} (ha : 0 < a) (hab : a ≤ u.β) :
    tan (a/2) *
      |u.s * (u.N^2 * u.s * ∫ φ in (0:ℝ)..a, sin φ * u.gap φ) - u.s*u.force| ≤ u.work := by
  have hm : tan (a/2) ≤ tan (u.β/2) :=
    strictMonoOn_tan.monotoneOn (between u.β_lt ⟨ha,hab⟩)
      (between u.β_lt ⟨u.β_pos,le_rfl⟩) (by gcongr)
  have hs := sin_nonneg_of_nonneg_of_le_pi u.β_pos.le u.β_lt.le
  have h₁ : Set.uIcc 0 a ⊆ Set.uIcc 0 u.β := by
    rw [uIcc_of_le ha.le,uIcc_of_le u.β_pos.le]
    exact Icc_subset_Icc le_rfl hab
  have h₂ : Set.uIcc a u.β ⊆ Set.uIcc 0 u.β := by
    rw [uIcc_of_le hab,uIcc_of_le u.β_pos.le]
    exact Icc_subset_Icc ha.le le_rfl
  have hi := u.sine.mono_set h₁
  have hj := u.sine.mono_set h₂
  have hk := u.weight.mono_set h₂
  have hl := u.weight.mono_set h₁
  have hw := intervalIntegral.integral_mono_on hab (hj.const_mul (tan (a/2))) hk (by
    intro φ hφ
    have hp := ha.trans_le hφ.1
    have hm' := strictMonoOn_tan.monotoneOn (between u.β_lt ⟨ha,hab⟩)
      (between u.β_lt ⟨hp,hφ.2⟩) (div_le_div_of_nonneg_right hφ.1 (by norm_num))
    rw [← mul_assoc,← ArcTail.tangent_identity hp (hφ.2.trans_lt u.β_lt)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm'
      (sin_nonneg_of_nonneg_of_le_pi hp.le (hφ.2.trans u.β_lt.le)))
      (u.nonneg φ ⟨hp.le,hφ.2⟩))
  rw [intervalIntegral.integral_const_mul] at hw
  have hw₀ := intervalIntegral.integral_nonneg (μ := volume)
    (f := fun φ => (1-cos φ)*u.gap φ) ha.le fun φ hφ =>
      mul_nonneg (sub_nonneg.mpr (cos_le_one φ)) (u.nonneg φ ⟨hφ.1,hφ.2.trans hab⟩)
  have hn := intervalIntegral.integral_nonneg (μ := volume)
    (f := fun φ => sin φ * u.gap φ) hab fun φ hφ =>
      mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (ha.le.trans hφ.1) (hφ.2.trans u.β_lt.le))
        (u.nonneg φ ⟨ha.le.trans hφ.1,hφ.2⟩)
  have hp := mul_nonneg (mul_nonneg (mul_nonneg u.N_pos.le u.s_pos.le) hs) u.ray_nonneg
  have he : u.s * u.force - u.s * (u.N^2 * u.s * ∫ φ in (0:ℝ)..a, sin φ * u.gap φ) =
      u.N * u.s * sin u.β * u.ray + (u.N*u.s)^2 * ∫ φ in a..u.β, sin φ * u.gap φ := by
    rw [ArcTail.force,← intervalIntegral.integral_add_adjacent_intervals hi hj]
    ring
  rw [abs_sub_comm,he,abs_of_nonneg (add_nonneg hp (mul_nonneg (sq_nonneg _) hn)),
    ArcTail.work,← intervalIntegral.integral_add_adjacent_intervals hl hk]
  linarith only [mul_le_mul_of_nonneg_right hm hp,
    mul_le_mul_of_nonneg_left hw (sq_nonneg (u.N*u.s)),
    mul_nonneg (sq_nonneg (u.N*u.s)) hw₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
