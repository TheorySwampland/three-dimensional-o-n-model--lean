module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Slide

/-! Spatial support is a closed additive condition on both inputs and graph activities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local

open Network Network.Flow Acceleration Acceleration.Bundle
open Precision.Circuit (Supported)
open scoped Classical
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

variable {κ E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Frame κ}
    {u r q : ℝ} {U : Finset Site}

def withinSites (E : Type) [NormedAddCommGroup E] (U : Finset Site) :
    AddSubgroup (Sheet Site E) where
  carrier := {x | ∀ i ∉ U, x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    change x i + y i = 0
    rw [hx i hi,hy i hi,add_zero]
  neg_mem' := by
    intro x hx i hi
    change -(x i) = 0
    rw [hx i hi,neg_zero]

def withinGraph (F : Frame κ) (u r q : ℝ) (U : Finset Site) :
    AddSubgroup (Activity F u r) where
  carrier := {x | Supported q U x}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro x y hx hy X hX
    rw [map_add,hx X hX,hy X hX,add_zero]
  neg_mem' := by
    intro x hx X hX
    rw [map_neg,hx X hX,neg_zero]

theorem sites_closed : IsClosed (withinSites E U : Set (Sheet Site E)) := by
  change IsClosed {x : Sheet Site E | ∀ i ∉ U, x i = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (get (fun _ : Site => E) i).continuous continuous_const

theorem graph_closed : IsClosed (withinGraph F u r q U : Set (Activity F u r)) := by
  change IsClosed {x : Activity F u r | ∀ X, ¬ X ⊆ U → view F u r (q^2) X x = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun X => isClosed_iInter fun _ =>
    isClosed_eq (view F u r (q^2) X).continuous continuous_const

theorem graph_single {x : Sheet Site (Slot.Mass F u)} (h : x ∈ withinSites (Slot.Mass F u) U) :
    (x,0) ∈ withinGraph F u r q U := by
  intro X hX
  by_cases he : X.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp he
    rw [view_singleton,singleton_apply]
    change Start.move F u r i (Support.toSingle r (x i)) = 0
    rw [h i (fun hi => hX (Finset.singleton_subset_iff.mpr hi)),map_zero,map_zero]
  exact view_zero he x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
