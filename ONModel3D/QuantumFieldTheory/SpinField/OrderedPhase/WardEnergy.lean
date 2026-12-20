module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardEnergyBasic
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardGrid
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Stiffness
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Both lattice expressions in the Ward bound tend to the same Dirichlet
energy when the scalar field is tested against the negative Laplacian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter
open Critical (RealTest)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
open scoped Topology

theorem scale_stiffness_eq (R : Scale) (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    R.val⁻¹ * stiffness (compactSample R f hf) =
      ∑ i : Fin 3, ∑' x : Site, (R.val⁻¹)^3 * gridSlope R f i x ^ 2 := by
  rw [stiffness_eq_tsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  rw [compactSample_apply, compactSample_apply, gridSlope]
  have hR := R.property.ne'
  field_simp

variable {R : ℕ → Scale}

theorem tendsto_stiffness (hR : Tendsto R atTop atTop) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun n => (R n).val⁻¹ * stiffness (compactSample (R n) f hf))
      atTop (𝓝 (gradientEnergy f)) := by
  simp only [scale_stiffness_eq, gradientEnergy]
  exact tendsto_finsetSum _ fun i _ => tendsto_gridSlope_sq hR f hf i

theorem tendsto_sample_negativeLaplace (hR : Tendsto R atTop atTop) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun n => ((R n).val⁻¹)^3 * (∑ x ∈ (compactSample (R n) f hf).support,
      f (samplePoint (R n) x) * negativeLaplace f (samplePoint (R n) x)))
      atTop (𝓝 (gradientEnergy f)) := by
  simpa only [integral_mul_negativeLaplace] using
    tendsto_sample_product hR f (negativeLaplace f) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
