module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Located

/-! Promote the observation to the expanded board on any smaller outer
window. The original and the restarted masks agree on that window. -/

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

variable [Nonempty B] [Nonempty U]

def Located.target (u : Located h b s a Q) (e : Extends L R k) (hl : R.Separate)
    {O : Finset Site} (ho : O ⊆ box N) :
    Target R b s (k+1+n) O (pullback Q (e.project b)) where
  mask := a
  root z hz := e.node n z (h.root (ho hz))
  visible x y z hz hv :=
    (e.projected_prefix x y ⟨(n,z),h.root (ho hz)⟩).mp (u.visible _ _ _ (ho hz) hv)
  kept x y z hz hv :=
    u.kept _ _ _ (ho hz) ((e.projected_prefix x y ⟨(n,z),h.root (ho hz)⟩).mpr hv)
  inner x y z hz he :=
    u.full _ _ _ fun w hw =>
      e.projected_eq x y w (he _ ((e.below hl _ _).mpr (hw.1 (ho hz))))
  outer x y he z hz := by
    refine u.full _ _ _ fun w hw => e.projected_eq x y w (he _ ?_)
    intro j hj hb
    have hu := (e.below hl (.inr ⟨(n,j),h.root (ho hj)⟩) w).mp hb
    exact hz ((hw.2 _ (ho hj) hu).symm ▸ hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
