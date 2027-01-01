module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Disk
import Mathlib.Tactic.Positivity

/-! The weighted disk area is strictly positive at every nonzero
opening, so it can be used to calibrate the primary coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Column

open MeasureTheory Real Set Metric

variable {D : ℝ} {y z : ℂ}
open Critical

def mass (z : ℂ) (D : ℝ) (R : Spacing) :=
  (∫ y in ball z D, weight z D y) / R.val^3

theorem weight_pos (hy : y ∈ ball z D) : 0 < weight z D y := by
  have he : ‖y-z‖ < D := by simpa only [mem_ball,dist_eq_norm] using hy
  have hd : 0 < D := (norm_nonneg _).trans_lt he
  exact div_pos (mul_pos pi_pos (sub_pos.mpr (pow_lt_pow_left₀ he (norm_nonneg _) two_ne_zero))) hd

theorem mass_pos (z : ℂ) (hD : 0 < D) (R : Spacing) : 0 < mass z D R := by
  have hi : IntegrableOn (weight z D) (ball z D) :=
    ((weight_continuous z D).continuousOn.integrableOn_compact
      (isCompact_closedBall z D)).mono_set ball_subset_closedBall
  have hn : (0:ℂ → ℝ) ≤ᵐ[volume.restrict (ball z D)] weight z D :=
    (ae_restrict_mem measurableSet_ball).mono fun _ hy => (weight_pos hy).le
  apply div_pos _ (pow_pos R.property 3)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn hi]
  exact (measure_ball_pos volume z hD).trans_le
    (measure_mono fun y hy => ⟨(weight_pos hy).ne',hy⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Column
end
