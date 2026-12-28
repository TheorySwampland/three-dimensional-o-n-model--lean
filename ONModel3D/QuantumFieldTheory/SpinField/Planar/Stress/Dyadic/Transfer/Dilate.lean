module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Scale

/-! Rigid-motion differentiation in the local units of a single sensor.
Scaling the position changes the translation generators and leaves
their angular partners unchanged. The bracket is respected exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Variation

open Matrix Response.Root StatisticalMechanics.PhaseDiagram

theorem dilate_bracket (d : ℝ) (X Y : Motion) :
    bracket (dilate d X) (dilate d Y) = dilate d (bracket X Y) := by
  simp only [bracket, dilate, map_smul, smul_sub]

theorem dilate_value (d : ℝ) (x : Point 2) (a : Label) (X : Motion) :
    value (globalProbe (d • x) a) (dilate d X) = value (globalProbe x a) X * cost d a := by
  by_cases ha : a.1 = 0
  · simp [value, globalProbe, moment, probe, cost, dilate, ha, map_smul,
      dotProduct_smul, smul_dotProduct]
    ring
  · simp [value, globalProbe, moment, probe, cost, dilate, ha]

/-- The two derivatives expressed in the window's own units. -/
def scaledSecond (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (d : ℝ) (a b : Label) : C(Point 2, ℝ) :=
  secondFunction W k g (d • x) (dilate d (probe a)) (dilate d (probe b))

theorem scaledSecond_bracket (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (d : ℝ) (a b : Label) :
    scaledSecond W k g x d b a - scaledSecond W k g x d a b =
      ∑ c, (value (globalProbe x c) (bracket (probe a) (probe b)) * cost d c) •
        sensorFunction W k g (some c) := by
  ext y
  simp only [ContinuousMap.sub_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    scaledSecond, secondFunction, sensorFunction, ContinuousMap.coe_mk, smul_eq_mul,
    profile_bracket, dilate_bracket, generator_basis, dilate_value]

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
