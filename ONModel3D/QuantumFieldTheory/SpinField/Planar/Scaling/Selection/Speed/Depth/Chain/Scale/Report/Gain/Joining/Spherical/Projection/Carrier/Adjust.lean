module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Tracks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Add a second, measured realization to the ordinary channel.
The change of variables preserves the mixed component and the
local reading, and is bounded in both directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

variable (A : E →L[ℝ] G)

def adjust : State E G →L[ℝ] State E G :=
  (regular.prod (picture + A.comp regular)).prod mixed

theorem adjusted (x : State E G) : adjust A x = ((x.1.1,x.1.2+A x.1.1),x.2) := rfl

theorem adjust_norm : ‖adjust A‖ ≤ 1+‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [adjusted,add_mul,one_mul]
  apply estimate
  · exact (first x).trans (le_add_of_nonneg_right (by positivity))
  · exact (norm_add_le _ _).trans (add_le_add (second x) (A.le_opNorm_of_le (first x)))
  exact (third x).trans (le_add_of_nonneg_right (by positivity))

def adapted : State E G ≃L[ℝ] State E G where
  toLinearMap := (adjust A).toLinearMap
  invFun := adjust (-A)
  left_inv x := by simp [adjusted]
  right_inv x := by simp [adjusted]
  continuous_toFun := (adjust A).continuous
  continuous_invFun := (adjust (-A)).continuous

theorem adapt_pure (x : E) :
    adjust A (pure x) = pure x + ((0,A x),0) := by
  change ((x,0+A x),(0:G)) = ((x+0,0+A x),0+0)
  rw [add_zero,add_zero]

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
theorem auxiliary (y : G) : ‖(((0:E),y),(0:G))‖ = ‖y‖ := by
  simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg y),max_eq_left (norm_nonneg y)]

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
