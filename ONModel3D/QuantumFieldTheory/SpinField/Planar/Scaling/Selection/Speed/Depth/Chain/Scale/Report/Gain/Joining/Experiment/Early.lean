module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Target

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Trim

/-! The upper levels of a restarted table can be discarded from all
exterior observations that already stop at the tested layer. -/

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

structure Early (L : Layout m) (n : ℕ) (Q : Ports (L.State B U)) : Prop where
  trans : ∀ z x y w, Q.all z x y → Q.all z y w → Q.all z x w
  low : ∀ x y, (∀ i, L.level i ≤ n+1 → x i = y i) → ∀ z, Q.all z x y

variable [Nonempty B] [Nonempty U]

theorem Located.outer (u : Located h b s a Q) (e : Extends L R k) (hl : R.Separate)
    {O : Finset Site} (ho : O ⊆ box N) (ha : Early L n Q) :
    (u.target e hl ho).Outer := by
  intro x y he z hz
  let w : R.State B U := fun i => if R.level i ≤ k+1+n+1 then x i else y i
  have hw : Q.all z (e.project b x) (e.project b w) := by
    refine ha.low _ _ (fun i hi => e.projected_eq x w i ?_) z
    exact (ite_eq_left (show R.level (e.source i) ≤ k+1+n+1 by rw [e.source_level]; omega)).symm
  refine ha.trans z _ _ _ hw ((u.target e hl ho).outer w y ?_ z hz)
  intro i hi
  by_cases he' : R.level i ≤ k+1+n+1
  · exact (ite_eq_left he').trans (he i he' hi)
  exact ite_eq_right he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
