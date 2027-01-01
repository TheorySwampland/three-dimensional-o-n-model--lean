module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Index

/-! The spatial involution intertwines the two support projections
on the common graph space, including the deletion of invalid labels. -/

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

variable {T : Finset (Cell n)}

theorem cells_iff : M.Valid Cell.center s (T.image Cell.mirror) g.mirror ↔
    M.Valid Cell.center s T g := by
  refine ⟨fun h => ?_,cells⟩
  have hh := cells h
  rw [Finset.image_image,show Cell.mirror ∘ Cell.mirror = (id : Cell n → Cell n) from
    funext Cell.mirror_mirror,Finset.image_id,Graph.mirror_mirror] at hh
  exact hh

def project (M : Model F) (q : I → Space) (s : ℝ) (S : Finset I) : N Graph →L[ℝ] N Graph :=
  (M.forget q s S).comp (M.restrict q s S)

theorem project_raw (h : M.Valid q s S g) : project M q s S (M.raw s g) = M.raw s g := by
  let a : M.Label q s S := ⟨g,h⟩
  rw [project,ContinuousLinearMap.comp_apply,M.restrict_raw q s S a,M.forget_atom]

theorem project_forget (x : M.support q s S) :
    project M q s S (M.forget q s S x) = M.forget q s S x := by
  rw [project,ContinuousLinearMap.comp_apply,M.recover]

theorem project_reflect (M : Model F) (s : ℝ) (T : Finset (Cell n)) (x : N Graph) :
    project M Cell.center s (T.image Cell.mirror) (reflect x) =
      reflect (project M Cell.center s T x) := by
  apply N.ext
  intro L
  simp only [project,ContinuousLinearMap.comp_apply,Model.forget,Model.restrict,reflect,
    N.eval_reindex,N.eval_push]
  refine congrArg (N.eval _ x) (Table.ext fun g => ?_)
  simp only [N.pull_apply,N.pre_apply]
  by_cases hg : M.Valid Cell.center s T g
  · have hf := cells hg
    rw [Set.indicator_of_mem hf,Set.indicator_of_mem hg,Model.pick,dite_eq_left hf,
      Model.pick,dite_eq_left hg]
  have hf := mt cells_iff.mp hg
  rw [Set.indicator_of_notMem hf,Set.indicator_of_notMem hg,zero_mul,zero_mul]

theorem project_neg (M : Model F) (q : I → Space) (s : ℝ) (S : Finset I) (x : N Graph) :
    project M q s S (neg x) = neg (project M q s S x) := by
  apply N.ext
  intro L
  simp only [project,ContinuousLinearMap.comp_apply,Model.forget,Model.restrict,neg,
    N.eval_reindex,N.eval_push]
  refine congrArg (N.eval _ x) (Table.ext fun g => ?_)
  simp only [N.pull_apply,N.pre_apply,id_eq,Function.comp_apply]
  by_cases hg : M.Valid q s S g
  · rw [Model.pick,dite_eq_left hg,mul_left_comm]
  rw [Set.indicator_of_notMem (show g ∉ {g | M.Valid q s S g} from hg),zero_mul,mul_zero,
    zero_mul]

end Reflected

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
