module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Control
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Volume

/-! The two charge correlation is at most twice the square of the ordinary correlation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Bridge Threshold
open Qualification (amplitude)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem charge_kernel_le (hν : IsFreeBoundaryState betaChi ν) (x : Site) :
    Charge.kernel ν x ≤ 2 * twoPoint ν x ^ 2 := by
  have ht : 0 ≤ Bridge.deficit ν 0 0 (-x) (-x) := by
    rw [StatisticalMechanics.free_unique hν free_at_chi]
    exact deficit_nonneg betaChi_pos.le _ _ _ _
  rw [Bridge.deficit,ResidencePower.fourPoint_kernel hν,sub_zero,zero_sub,neg_neg,← twoPoint_eq,
    Threshold.twoPoint_neg hν] at ht
  linarith only [ht]

theorem charge_axial_le (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) :
    Charge.axial ν r ≤ 2 * axial ν r ^ 2 := charge_kernel_le hν _

theorem amplitude_le (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) :
    amplitude ν r ≤ Real.sqrt 2 * axial ν r := by
  refine (Real.sqrt_le_sqrt (charge_axial_le hν r)).trans_eq ?_
  rw [Real.sqrt_mul zero_le_two,Real.sqrt_sq (Threshold.axial_nonneg hν r)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
