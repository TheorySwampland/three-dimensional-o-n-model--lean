module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Face
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A sphere arm uses the fixed normal chart of its face. The
coordinate of the child is not generally the origin of this chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Arm

variable {v w : Space} {a : Spacing} {g : Graph}

structure Anchor (w : Space) where
  pole : Space
  norm : ‖pole‖ = 1
  point : Atlas.chart pole (Atlas.coord pole w) = w
  half : 1/2 ≤ Atlas.unit (Atlas.coord pole w)

namespace Anchor

def cell (x : Atlas.Cell n) : Anchor x.center :=
  ⟨x.face.normal,x.face.normal_norm,x.recover,x.distortion⟩

variable (h : Anchor w)

def center := Atlas.coord h.pole w

def factor := Atlas.unit h.center

theorem upper : h.factor ≤ 1 := Atlas.unit_le _

theorem bounded : radius h.center ≤ 2 := by
  have he := Atlas.unit_eq h.center
  have ht : 1/2 ≤ Atlas.unit h.center := h.half
  have hh := mul_le_mul_of_nonneg_right ht (show (0:ℝ) ≤ 4 + radius h.center ^ 2 by positivity)
  nlinarith only [he,hh]

include h in
theorem unit : ‖w‖ = 1 := by
  exact (congrArg (fun z : Space => ‖z‖) h.point.symm).trans (Atlas.chart_norm _ _)

theorem length : 1 ≤ dist w (-h.pole) := by
  have he := Graph.chart_pole h.norm h.center
  change dist (Atlas.chart h.pole (Atlas.coord h.pole w)) (-h.pole) = _ at he
  rw [h.point] at he
  rw [he]
  have ht : 1/2 ≤ Atlas.unit h.center := h.half
  nlinarith only [ht,Real.sq_sqrt (Atlas.unit_pos h.center).le,Real.sqrt_nonneg (Atlas.unit h.center)]

end Anchor

end Arm


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
