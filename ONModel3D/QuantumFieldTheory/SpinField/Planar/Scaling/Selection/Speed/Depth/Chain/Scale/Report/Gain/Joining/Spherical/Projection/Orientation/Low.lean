module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Resolve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Port
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Action

/-! Reflection of the low array and the associated potential. The
radial low label is unchanged by reflection in the chosen chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Orientation

variable {n b m : ℕ} {μ c : ℝ}


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def low (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (Cell n → E) ≃ₗᵢ[ℝ] (Cell n → E) where
  toFun v x := v x.mirror
  invFun v x := v x.mirror
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := funext fun x => congrArg v x.mirror_mirror
  right_inv v := funext fun x => congrArg v x.mirror_mirror
  norm_map' v := by
    have h : ∀ x : Cell n, ‖v x.mirror‖ ≤ ‖v‖ := fun x => norm_le_pi_norm v _
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr h) ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => ?_
    have he := norm_le_pi_norm (fun y : Cell n => v y.mirror) x.mirror
    rwa [Cell.mirror_mirror] at he

theorem twice (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Function.Involutive (low n E) := fun v => funext fun x => congrArg v x.mirror_mirror

theorem rate_eq (n : ℕ) (τ a : ℝ) (z : Space) (x : Cell n) :
    rate n τ a z x = rate n τ a (flip z) x.mirror := by
  rw [rate,rate,x.center_mirror,flip_dist]

theorem low_weight (τ a : ℝ) (z : Space) (v : Cell n → E) :
    Locality.weight (rate n τ a z) (low n E v) =
      low n E (Locality.weight (rate n τ a (flip z)) v) := by
  funext x
  change exp (rate n τ a z x) • v x.mirror =
    exp (rate n τ a (flip z) x.mirror) • v x.mirror
  rw [rate_eq n τ a z x]

end Orientation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
