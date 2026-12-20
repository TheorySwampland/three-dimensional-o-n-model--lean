module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Majorant
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Scale
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Dilation preserves the inverse-square constant. The exceptional set
may depend on the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory Filter QFTInfra.Foundation Critical

variable {w : Point 2 → ℝ} {A : ℝ → ℝ}

theorem scaledDensity_nonneg (h : 0 ≤ᵐ[volume] w) (R : Scale) :
    0 ≤ᵐ[volume] scaledDensity w R := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Point 2))
    (inv_ne_zero R.property.ne')).ae h] with q hq
  exact mul_nonneg (sq_nonneg _) hq

theorem scaledDensity_eq_zero (hs : ∀ p ∉ frequencyCell, w p = 0) (R : Scale)
    {q : Point 2} (hq : R.val⁻¹ • q ∉ frequencyCell) : scaledDensity w R q = 0 := by
  rw [scaledDensity,hs _ hq,mul_zero]

theorem scaledDensity_le {C : ℝ} (h : ∀ᵐ p ∂volume, w p ≤ C / ‖p‖ ^ 2) (R : Scale) :
    ∀ᵐ q ∂volume, scaledDensity w R q ≤ C / ‖q‖ ^ 2 := by
  have hR := inv_pos.mpr R.property
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Point 2))
    hR.ne').ae h] with q hq
  refine (mul_le_mul_of_nonneg_left hq (sq_nonneg (R.val⁻¹))).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg hR.le,mul_pow,← mul_div_assoc,
    mul_div_mul_left _ _ (pow_ne_zero 2 hR.ne')]

theorem exists_scaledDensity_bound (ha : AxialProfile w A)
    (hs : ∀ p ∉ frequencyCell, w p = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Scale, ∀ᵐ q ∂volume, scaledDensity w R q ≤ C / ‖q‖ ^ 2 := by
  obtain ⟨C,hC,h⟩ := exists_density_bound ha hs
  exact ⟨C,hC,scaledDensity_le h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
