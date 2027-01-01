module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Reindex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Measure

/-! Push normal measures through the spatial mirror. The map is an
isometric involution and commutes with the independent internal sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Reflected

open Network Network.Flow
open Mixed (Graph)
open QFTInfra.Foundation (Point radius)
open Atlas (Space Cell)
open Registration (Model)
open scoped Classical

variable {κ I : Type} {F : Frame κ} {M : Model F} {D B s : ℝ}
    {q : I → Space} {S : Finset I} {g : Graph} {w : Space} {n : ℕ}

open Letter.Period.Magnetic (N)
open Mark (negative)
open Mark.Orbit (polarity)
open Polarity (neg)

def reflect : N Graph →L[ℝ] N Graph := N.reindex Graph.mirror Graph.measurable_mirror

theorem twice (x : N Graph) : reflect (reflect x) = x := by
  apply N.ext
  intro T
  rw [reflect,N.eval_reindex,N.eval_reindex]
  exact congrArg (N.eval _ x) (Table.ext fun g => by rw [N.pre_apply,N.pre_apply,Graph.mirror_mirror])

theorem norm (x : N Graph) : ‖reflect x‖ = ‖x‖ := by
  refine le_antisymm (N.reindex_bound _ _ _) ?_
  exact (congrArg (‖·‖) (twice x)).symm.trans_le (N.reindex_bound _ _ _)

def action : N Graph ≃ₗᵢ[ℝ] N Graph where
  toLinearMap := reflect.toLinearMap
  invFun := reflect
  left_inv := twice
  right_inv := twice
  norm_map' := norm

theorem raw (M : Model F) (s : ℝ) (g : Graph) :
    reflect (M.raw s g) = M.raw s g.mirror := by
  rw [Model.raw,Model.raw,map_smul,reflect,N.reindex_dirac,price]

theorem sign (g : Graph) : polarity negative g.mirror.word = polarity negative g.word := by
  rw [polarity,polarity]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (if (Graph.mirrorItem (g.word.2 i)).marks = 0 then
    negative.sign (Graph.mirrorItem (g.word.2 i)).pin.2.2 else 1) =
    if (g.word.2 i).marks = 0 then negative.sign (g.word.2 i).pin.2.2 else 1
  cases g.word.2 i <;> rfl

theorem commute (x : N Graph) : reflect (neg x) = neg (reflect x) := by
  apply N.ext
  intro T
  rw [reflect,neg,N.eval_reindex,N.eval_push,N.eval_push,N.eval_reindex]
  refine congrArg (N.eval _ x) (Table.ext fun g => ?_)
  simp only [N.pull_apply,N.pre_apply,id_eq,Function.comp_apply,sign]

end Reflected

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
