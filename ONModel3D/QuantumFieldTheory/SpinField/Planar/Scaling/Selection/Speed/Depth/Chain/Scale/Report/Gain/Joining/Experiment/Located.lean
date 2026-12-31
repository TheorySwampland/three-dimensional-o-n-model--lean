module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Assigned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Parent

/-! A local observation on the retained trial is also a local observation
on the deeper board. Its earlier disclosures see the same parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter
open Joining.Shield.Frontier.Letter.Physical (daughter Closed)
open Joining.Shield.Layer (Target Mask Below)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile index_mem)
open Recovery.Layer.Band.Tree (child child_mem extent combine grid child_child offset index_iff)
open scoped Classical

variable {m i k n N : ℕ} {L R : Layout m} {z : Site}

open History (Stage grade)
open Joining.Shield.Layer.Sensor (parent)
open Joining.Shield.Layer (selectedPrefix)
open Joining.Shield.Frontier.Letter.Physical (feed_zero feed_succ extract)
open Recovery.Letter (Word)
variable {B U : Type} {b : U → B} {s : List (Stage (Word B m × U))}
    {h : L.Area n N} {Q : Ports (L.State B U)} {a : Mask s.length}

structure Located (h : L.Area n N) (b : U → B) (s : List (Stage (Word B m × U)))
    (a : Mask s.length) (Q : Ports (L.State B U)) : Prop where
  full : ∀ x y z, h.Equal z x y → Q.all z x y
  visible : ∀ x y z (hz : z ∈ box N), Q.visible z x y →
    selectedPrefix b s a ⟨(n,z),h.root hz⟩ x y
  kept : ∀ x y z (hz : z ∈ box N), selectedPrefix b s a ⟨(n,z),h.root hz⟩ x y →
    Q.kept z x y

namespace Extends

variable [Nonempty U] (e : Extends L R k)

theorem projected_eq (x y : R.State B U) (i : L.Index)
    (he : x (e.source i) = y (e.source i)) : e.project b x i = e.project b y i := by
  cases i with
  | inr z => exact he
  | inl p =>
    have hz := e.node 0 p.1.val ((L.base _).mpr p.1.property)
    change b (R.atom k x _) = b (R.atom k y _)
    rw [R.atom_eq x (R.closed k _ hz p.2),R.atom_eq y (R.closed k _ hz p.2)]
    exact congrArg b he

theorem projected_parent [Nonempty B] (x : R.State B U) (z : ↥L.nodes) :
    parent b z (e.project b x) = parent b (e.embed z) x := by
  refine Prod.ext ?_ rfl
  rcases z with ⟨⟨_|i,z⟩,hz⟩
  · exact (feed_zero (b := b) (e.project b x) hz).trans ((e.input x ((L.base z).mp hz)).trans
      (feed_succ x (e.node 0 _ hz)).symm)
  exact (feed_succ (b := b) (e.project b x) hz).trans ((e.word x hz).trans
    (feed_succ x (e.node (i+1) _ hz)).symm)

theorem projected_prefix [Nonempty B] (x y : R.State B U) (z : ↥L.nodes) :
    selectedPrefix b s a z (e.project b x) (e.project b y) ↔
    selectedPrefix b s a (e.embed z) x y := by
  simp only [selectedPrefix,e.projected_parent]
  rfl

end Extends

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
