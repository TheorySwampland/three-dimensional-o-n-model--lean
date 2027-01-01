module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Daughter

/-! Express the transfer as a function of just the newly frozen child values and the next complete parent word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable [Fintype B] (q : Law B) (K : Rules B m) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (g : (↥A → B) → ℝ)

variable {j : ℕ} {V Y : Finset Site}

open Recovery.Layer.Band.Tree (child)

omit [Fintype B] in
theorem CoversLayer.stops (h : CoversLayer A j V) : Stop.sites A j ⊆ V := by
  intro y hy
  obtain ⟨i,hi,he⟩ := (Stop.sites_iff _).mp hy
  have hu := h i (mem_filter.mpr ⟨first_live hi,congrArg Prod.fst he⟩)
  rwa [he] at hu

def stopInclude (h : CoversLayer A j V) : ↥(Stop.sites A j) ↪ ↥V :=
  ⟨fun i => ⟨i.val,h.stops i.property⟩,fun _ _ he => Subtype.ext (congrArg (fun i : ↥V => i.val) he)⟩

def awaiting (j : ℕ) (z : ↥L.nodes → B) (x : ↥(Stop.sites A j) → B)
    (y : ↥Y → B) :=
  waiting q K ha g (j+1) (freeze A j z x) y

omit [Fintype B] in
theorem freeze_at (h : CoversLayer A j V) (z : ↥L.nodes → B) (x : ↥V → B) :
    freeze A j z (x ∘ stopInclude h) = freeze A j z x := by
  funext i
  by_cases hi : Sum.inr i ∈ A
  · rw [freeze,freeze,ite_eq_left hi,ite_eq_left hi]
    by_cases hj : i.val.1 = j
    · have hm : i.val.2 ∈ Stop.sites A j := (Stop.sites_iff _).mpr ⟨i,hi,Prod.ext hj rfl⟩
      rw [overwrite,overwrite,dite_eq_left ⟨hj,hm⟩,dite_eq_left ⟨hj,h.stops hm⟩]
      rfl
    rw [overwrite,overwrite,dite_eq_right (fun he => hj he.1),dite_eq_right (fun he => hj he.1)]
  rw [freeze,freeze,ite_eq_right hi,ite_eq_right hi]

theorem awaiting_eq (h : CoversLayer A j V) (z : ↥L.nodes → B) (x : ↥V → B) :
    awaiting q K ha g j z (x ∘ stopInclude h) (Y := Y) =
      waiting q K ha g (j+1) (freeze A j z x) := by
  funext y
  rw [awaiting,freeze_at h]

theorem advance (h : CoversLayer A j V) (h' : CoversLayer A (j+1) Y)
    (hr : ∀ y, L.Regular (j+1) y) (hc : ∀ i : ↥Y, ∀ d, child m i.val d ∈ V)
    (z : ↥L.nodes → B) (x : ↥V → B) :
    waiting q K ha g j z x =
      (Law.array (rowAt K j hc x)).mean (awaiting q K ha g j z (x ∘ stopInclude h)) := by
  rw [awaiting_eq]
  exact waiting_next q K ha g h' hr hc z x

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
