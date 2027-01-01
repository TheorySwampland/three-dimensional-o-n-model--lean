module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Cauchy

/-! Coordinatewise complexification and projection preserve the exponential support estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Spherical.Projection Finset Real
open scoped Classical

variable {X : Type} [Fintype X] (c : Canvas X)
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    (p : Canvas.Form G) (r : X → ℝ)

theorem extension : Input (p.extend c) (c.change G r) r := by
  intro v x
  refine le_trans ?_ (c.root_bound ℝ G (c.change G r v) x)
  refine sum_le_sum fun i hi => ?_
  rw [p.read_extension c _ (mem_filter.mp hi).1,c.change_apply,norm_smul,
    Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (Cauchy.apply_le _ (p.unit i) _) (exp_pos _).le

theorem projection : Output (p.project c) (c.change G r) r := by
  intro z B hB hz
  refine (c.family ℝ G).bound _ B hB fun x => le_trans ?_ (hz x)
  refine sum_le_sum fun i hi => ?_
  change ‖c.atSet ℝ G i (c.change G r (p.project c z))‖ ≤ _
  rw [c.change_apply,norm_smul,Real.norm_of_nonneg (exp_pos _).le,
    p.read_real c _ (mem_filter.mp hi).1]
  exact mul_le_mul_of_nonneg_left (Cauchy.apply_le _ (p.cost i) _) (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
