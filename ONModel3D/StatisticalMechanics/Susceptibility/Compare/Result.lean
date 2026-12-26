module

public import ONModel3D.StatisticalMechanics.Susceptibility.Compare.Finite
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Cubic

/-! At fixed positive field, transfer a lower stiffness bound from the
planar susceptibility threshold to every point of the divergence set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Compare

open Filter PhaseDiagram
open QuantumFieldTheory.SpinField
open NonGaussian.Threshold (betaChi_eq betaChi_pos)

variable {β γ h : ℝ}

theorem planar_le (hβ : 0 < β) (hle : β ≤ γ) (hh : 0 < h) :
    Moment.planar β h ≤ 216 * Moment.planar γ h := by
  have hN : 2 ≤ (2 : ℕ+).val := by decide
  have ht := Kernel.tendsto_moment hN Ray.axes hβ hh 0
  have hu := Kernel.tendsto_radius hN Ray.axes (hβ.trans_le hle) hh
  have hs := le_of_tendsto_of_tendsto ht (hu.const_mul 72)
    (Eventually.of_forall (finite hβ.le hle hh))
  apply (mul_le_mul_of_nonneg_left (Kernel.moment_le hN Ray.axes hβ hh) (sq_nonneg h)).trans
  rw [mul_left_comm (h ^ 2) 3]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (sq_nonneg h))
    (by norm_num : (0 : ℝ) ≤ 3)).trans_eq ?_
  unfold Moment.planar Moment.load Moment.radial
  ring

theorem planar (hd : β ∈ divergenceSet 2) (hh : 0 < h) :
    Moment.planar NonGaussian.betaChi h ≤ 216 * Moment.planar β h := by
  apply planar_le betaChi_pos _ hh
  rw [betaChi_eq, ← Set.mem_Ici, ← Threshold.planar_threshold.2.2.2.1]
  exact (Common.divergence_iff le_rfl).mp hd

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Compare
end
