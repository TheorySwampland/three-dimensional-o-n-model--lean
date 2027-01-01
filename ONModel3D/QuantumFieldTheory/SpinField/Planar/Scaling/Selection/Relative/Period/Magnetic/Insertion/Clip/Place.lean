module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Score
import Mathlib.Tactic.Abel

/-! A marked word with one pin listed last is a legal copy of the same node set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical

open Network.Flow.Room (Cut Proper Inside Enclosure LocalAt socket)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {κ T : Type} {F : Network.Flow.Frame κ} {N : Tuning κ} {q g : Sphere}
    {w v : Family} {n : ℕ} {a : Fin w.1} {y : Point 2}

open Network.Flow.Joint.Density (pointSet indexed tipAt)
open Flow.Room (slot_eq)
open Filter MeasureTheory
open Flow.Mark (Leg)
open scoped Classical
variable {ι : Type}

open Joint.Density.Annulus (plain)
open Flow.Room (back back_mem back_surj)
open Mark.Tree (nodes_join nodes_leaf)
variable (hf : Fit F) (hw : Proper F w) (ha : (w.2 a).marks = 0)

theorem leaf_origin {x : Item} (hx : x.marks = 0) (i : Fin 1) :
    (leaf (socket x,x.color)).2 i = x := by
  rcases x with ⟨z,d,c⟩|⟨z,d,m⟩
  · rfl
  exact False.elim (Nat.succ_ne_zero m hx)

include hf hw ha

theorem restored : Proper F (plain (root w (w.2 a))) := by
  let q := socket (w.2 a)
  have hc := hw.root hf ha
  have hx : Proper F (leaf (q,(w.2 a).color)) := by
    refine ⟨fun i j h => (h (Subsingleton.elim (α := Fin 1) i j)).elim,fun i => ?_⟩
    erw [leaf_origin ha]
    exact hw.tuned a
  refine ⟨Legal.join hc.legal hx.legal ?_,Slot.tuned_join F hc.tuned hx.tuned⟩
  intro i j
  erw [leaf_origin ha]
  exact hw.legal (show back Differs (w.2 a) w i ≠ a from fun he => by
    have h := back_mem Differs (w.2 a) w i
    rw [he] at h
    exact h.elim (fun h => h rfl) (fun h => h rfl))

theorem restored_nodes : nodes (plain (root w (w.2 a))) = nodes w := by
  have hu : nodes (leaf (socket (w.2 a),(w.2 a).color)) = {w.2 a} := by
    ext i
    rw [mem_nodes,mem_singleton]
    exact ⟨fun ⟨j,h⟩ => h.symm.trans (leaf_origin ha j),
      fun hi => ⟨(0 : Fin 1),(leaf_origin ha _).trans hi.symm⟩⟩
  change nodes (join (sift Differs (w.2 a) w) (leaf (socket (w.2 a),(w.2 a).color))) = _
  rw [nodes_join,hu]
  ext x
  rw [mem_union,mem_singleton,mem_nodes,mem_nodes]
  constructor
  · rintro (⟨i,rfl⟩ | rfl)
    · exact ⟨back Differs (w.2 a) w i,rfl⟩
    exact ⟨a,rfl⟩
  rintro ⟨i,rfl⟩
  by_cases hi : a = i
  · exact Or.inr (congrArg w.2 hi.symm)
  obtain ⟨j,hj⟩ := back_surj (Grade.differs hf.one (Room.of_fit hf).large (hw.legal hi))
  exact Or.inl ⟨j,congrArg w.2 hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
