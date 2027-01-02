module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Translate.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Test

/-! Translate a whole history as a function of the original field. Its output need not be an observation on the translated grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed

open Filter Finset Real TreeJet WordJet PowerSeries Reference
open Lag.Puncture
open Lag.Puncture.Condition (Strong Moderate)
open Lag.Translate (Tracks)
open Exchange.Lift (view)
open scoped Classical Topology

variable {A : Type} {S : Finset Site} {a : Site} {D V : Set Site}
    {Y Z : (↥S → A) → Direction} {k : ℕ} {L : ℝ}

def moved (a : Site) (D : Set Site) : Set Site := {x | x-a ∈ D}

theorem widen (hy : Local D Y) (h : D ⊆ V) : Local V Y :=
  fun y z he => hy y z fun i hi => he i (h hi)

theorem reverse (ht : Tracks a Y Z) : Tracks (-a) Z Y := by
  intro y
  rw [← ht]
  simp only [neg_add_cancel_left]

theorem tracks_prod {I : Type} (E : Finset I)
    {u v : I → (↥S → A) → Direction} (h : ∀ i ∈ E, Tracks a (u i) (v i)) :
    Tracks a (∏ i ∈ E, u i) (∏ i ∈ E, v i) := by
  intro y
  simp only [Finset.prod_apply]
  exact prod_congr rfl fun i hi => h i hi y

theorem local_prod {I : Type} (E : Finset I) {u : I → (↥S → A) → Direction}
    (h : ∀ i ∈ E, Local D (u i)) : Local D (∏ i ∈ E, u i) := by
  intro x y he
  simp only [Finset.prod_apply]
  exact prod_congr rfl fun i hi => h i hi x y he

variable [Nonempty A]

def pull (a : Site) (Y : (↥S → A) → Direction) (v : ↥S → A) :=
  Y fun i => if hi : a+i.val ∈ S then v ⟨_,hi⟩ else Classical.arbitrary A

theorem pull_local (a : Site) (hy : Local D Y) : Local (moved a D) (pull a Y) := by
  intro x y he
  refine hy _ _ fun i hi => ?_
  split
  · exact he _ (by change a+i.val-a ∈ D; rwa [add_sub_cancel_left])
  rfl

theorem pull_tracks (hy : Local D Y) (h : ∀ v ∈ D, a+v ∈ S) : Tracks a Y (pull a Y) := by
  intro x
  refine hy _ _ fun i hi => ?_
  simp only [view,dite_eq_left (h i.val hi)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed
end
