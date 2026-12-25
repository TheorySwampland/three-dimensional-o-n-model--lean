module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Boundary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Result

/-! The inputs of the flat limit hold in every boundary state with at least two
components, large-charge/exponent.md. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical (susceptibility)
open QuantumFieldTheory.SpinField.NonGaussian (Mesh.Input Mesh.Input.of_zero)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem boundary_input (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) :
    Mesh.Input ν ∧ magnetization ν = 0 ∧ Tendsto (susceptibility ν) atTop atTop := by
  have hb := h.pos
  exact ⟨Mesh.Input.of_zero hN hb h.zero h.stationary h.gibbs,
    magnetization_eq_zero_of_neg (h.isotropic _), tendsto_atTop_mono h.linear
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat
