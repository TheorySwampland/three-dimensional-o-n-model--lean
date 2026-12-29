module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Definition
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The real density in the endpoint chart of the strip. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable def squeeze (q a : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 < 1-a*y then (1-a*y)^(q-2) * g (y/(1-a*y)) else 0

theorem squeeze_zero (q : ℝ) (g : ℝ → ℝ) : squeeze q 0 g = g := by
  funext y
  simp [squeeze]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
