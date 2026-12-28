module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale

/-! A single regular radius gives a positive lower bound for
the time unit. This absorbs the final holding interval, with
a constant uniform in the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay

open NonGaussian
open NonGaussian.Threshold (free_at_chi boxSum_pos)
open Scaling.Thermal.Length (X)

variable {p C : ℝ}

theorem unit_lower (hp : 1 < p) (hp' : p < 2) (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ j, Charge.Regular (X betaChi) p C (2^j) →
      1 ≤ M * Volume.unit (2^j) := by
  obtain ⟨ρ,hρ,hr⟩ := exists_between (by linarith only [hp] : 4-p < 3)
  obtain ⟨F,hF,h⟩ := Volume.transfer hp hp' hρ hr hC
  have h₀ := Relative.duration_pos free_at_chi ρ 0
  refine ⟨F / Relative.duration (StatisticalMechanics.PhaseDiagram.XY.freeState betaChi) ρ 0,div_pos (zero_lt_one.trans_le hF) h₀,fun j hj => ?_⟩
  rw [div_mul_eq_mul_div,one_le_div h₀]
  exact (Relative.duration_mono free_at_chi hr (Nat.zero_le j)).trans
    (Volume.duration_le (h j hj))

theorem reduced (hp : 1 < p) (hC : 0 < C) {t : ℕ} (ht : 1 ≤ t)
    (h : Charge.Regular (X betaChi) p C t) :
    Charge.Regular (X betaChi) (1+(p-1)/2) C t := by
  intro r hr hrt
  have hv : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hu : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  exact (h r hr hrt).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (div_pos hu hv)
      ((div_le_one hv).mpr (Nat.cast_le.mpr hrt)) (by linarith only [hp])) hC.le)
    (boxSum_pos free_at_chi t).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay
end
