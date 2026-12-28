module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Mixed

/-! Vanishing of the transverse bridge implies the pressure test for double pinning. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem smallSoft (ht : Current.BoundedTwist) (h : Small ν) : Pressure.SmallSoft ν := by
  intro ε he
  obtain ⟨C,_,hc⟩ := bound ht
  let d := Real.log (1 + ε) / (Real.pi / 2 * Real.exp (2 * C))
  have hd : 0 < d := div_pos (Real.log_pos (by linarith)) (by positivity)
  have hf : Real.exp (Real.pi / 2 * (Real.exp (2 * C) * d)) = 1 + ε := by
    rw [← mul_assoc, show Real.pi / 2 * Real.exp (2 * C) * d = Real.log (1 + ε) from
      mul_div_cancel₀ _ (show Real.pi / 2 * Real.exp (2 * C) ≠ 0 by positivity),
      Real.exp_log (by positivity)]
  obtain ⟨K,hK,hk⟩ := h d hd
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_gt_atTop 0, hc, hk] with R hR hC hkr
  obtain ⟨w,hw,hs⟩ := hkr
  refine ⟨w,hw,fun o t ht' => ?_⟩
  have h' := soft o hR hw.1 ht'.le (hC o t ht' w hw.1 hw.2.1) hd.le (hs o t ht')
  dsimp only at h'
  rw [hf] at h'
  exact h'

theorem small (ht : Current.BoundedTwist) (h : Small ν) : Pressure.Small ν :=
  Pressure.Small.of_soft (smallSoft ht h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive
end
