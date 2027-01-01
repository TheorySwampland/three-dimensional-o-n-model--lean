module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Map

/-! The normal measures on a support form a complemented subspace
of one common space of spherical measures. Restriction deletes
invalid labels rather than moving them to a different support. -/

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


def vacuum : Graph :=
  ⟨⟨0,Fin.elim0⟩,Fin.elim0,fun i => Fin.elim0 i⟩

namespace Model

variable (M : Model F) (u : I → Atlas.Space) (s : ℝ) (t : Finset I)

theorem vacuum_valid : M.Valid u s t vacuum :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

def pick (g : Graph) : M.Label u s t :=
  if h : M.Valid u s t g then ⟨g,h⟩ else ⟨vacuum,M.vacuum_valid u s t⟩

theorem pick_val (x : M.Label u s t) : M.pick u s t x.val = x := by
  rw [pick,dite_eq_left x.property]

theorem measurable_pick : Measurable (M.pick u s t) := by
  have he : M.pick u s t = fun g =>
      (⟨if M.Valid u s t g then g else vacuum,by
        split
        · assumption
        exact M.vacuum_valid u s t⟩ : M.Label u s t) := by
    funext g
    apply Subtype.ext
    unfold pick
    split <;> rfl
  rw [he]
  exact (Measurable.ite (M.measurable_valid u s t) measurable_id measurable_const).subtype_mk

def forget : M.support u s t →L[ℝ] N Graph :=
  N.reindex Subtype.val measurable_subtypeVal

def restrict : N Graph →L[ℝ] M.support u s t :=
  N.push (M.pick u s t) ({g | M.Valid u s t g}.indicator (fun _ => 1))
    (M.measurable_pick u s t) (measurable_const.indicator (M.measurable_valid u s t))
    zero_le_one (fun g => by unfold Set.indicator; split <;> simp)

theorem forget_bound : ‖M.forget u s t‖ ≤ 1 := N.norm_reindex_le _ _

theorem restrict_bound : ‖M.restrict u s t‖ ≤ 1 := N.norm_push_le _ _ _ _ _ _

theorem recover (x : M.support u s t) : M.restrict u s t (M.forget u s t x) = x := by
  apply N.ext
  intro f
  rw [restrict,forget,N.eval_push,N.eval_reindex]
  refine congrArg (N.eval _ x) (Table.ext fun g => ?_)
  rw [N.pre_apply,N.pull_apply,Set.indicator_of_mem g.property,pick_val,one_mul]

def raw (g : Graph) : N Graph := M.price s g • N.dirac g

theorem forget_atom (x : M.Label u s t) : M.forget u s t (M.atom x) = M.raw s x.val := by
  rw [atom,forget,map_smul,N.reindex_dirac]
  rfl

theorem restrict_raw (x : M.Label u s t) : M.restrict u s t (M.raw s x.val) = M.atom x := by
  rw [← M.forget_atom u s t x,M.recover]

end Model


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
