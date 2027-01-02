module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Transition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Batch

/-! In a complete rectangular layer the padded child-word stencil uses no pad. It is exactly the finite experiment row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable [Fintype B] (q : Law B) (K : Rules B m) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (g : (↥A → B) → ℝ)

variable {j : ℕ} {V Y : Finset Site}

open Precision.Circuit (boxes child_mem_iff)
open Experiment.Layout (upper mem_upper forest mem_tiers)
open Recovery.Layer.Band.Tree (child child_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Translation (Tilt)
open Precision.Circuit.Roster (Words lawsAt)
open Calibration.Parent (address)
variable {Z : Finset Site}

theorem row_laws (pad : B) (h : ∀ i : ↥Y, ∀ d, child m i.val d ∈ V)
    (x : Words B V) :
    rowAt K j h x = lawsAt pad (K j) x := by
  funext i
  refine congrArg (K j i.val) (funext fun d => ?_)
  change x ⟨_,h i d⟩ = Precision.Circuit.Roster.get pad x (address i.val d)
  exact (Precision.Circuit.Roster.get_mem pad x (h i d)).symm

def captureWord (h : Stop.sites A j ⊆ Z)
    (z : ↥L.nodes → B) (x : Words B Z) : ↥L.nodes → B :=
  freeze A j z (Precision.Circuit.Roster.pull h x)

def onward (h : Stop.sites A j ⊆ Z) (z : ↥L.nodes → B) (x : Words B Z)
    (y : Words B Y) :=
  waiting q K ha g (j+1) (captureWord h z x) y

theorem forward (pad : B) (h : Stop.sites A j ⊆ Z)
    (h₁ : Z ⊆ V) (h₂ : CoversLayer A (j+1) Y)
    (hr : ∀ y, L.Regular (j+1) y) (hc : ∀ i : ↥Y, ∀ d, child m i.val d ∈ V)
    (z : ↥L.nodes → B) (x : Words B V) :
    waiting q K ha g j z x = (Law.array (lawsAt (A := Y) pad (K j) x)).mean
      (onward q K ha g h z (Precision.Circuit.Roster.pull h₁ x)) := by
  have he : captureWord h z (Precision.Circuit.Roster.pull h₁ x) = freeze A j z x := by
    funext i
    unfold captureWord freeze overwrite
    by_cases hi : Sum.inr i ∈ A
    · rw [ite_eq_left hi,ite_eq_left hi]
      by_cases hj : i.val.1 = j
      · have hs : i.val.2 ∈ Stop.sites A j :=
          (Stop.sites_iff _).mpr ⟨i,hi,Prod.ext hj rfl⟩
        rw [dite_eq_left (And.intro hj hs),dite_eq_left (And.intro hj (h₁ (h hs)))]
        rfl
      simp [hj]
    simp [hi]
  rw [waiting_next q K ha g h₂ hr hc,row_laws K pad]
  unfold onward
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
