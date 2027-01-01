module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Before

/-! Eliminate a row before the first stop by the actual spatial transition. A change in the covering box does not change the reading on its live indices. -/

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
open Recovery.Layer.Band.Tree (combine child child_mem transition extent transition_merge)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_tile)
open Growth (spatial)
variable {N k : ℕ}

theorem waiting_restrict (hv : CoversLayer A j V) (hy : CoversLayer A j Y)
    (z : ↥L.nodes → B) (w : Site → B) :
    waiting q K ha g j z (V.restrict w) = waiting q K ha g j z (Y.restrict w) := by
  refine later_uses q K ha g j _ _ ?_
  intro i hi
  obtain ⟨hi,hj|⟨hj,_⟩⟩ := mem_filter.mp hi
  · have hl : i ∈ layer A j := mem_filter.mpr ⟨hi,hj⟩
    rw [overwrite,overwrite,dite_eq_left ⟨hj,hv _ hl⟩,dite_eq_left ⟨hj,hy _ hl⟩]
    rfl
  rw [overwrite,overwrite,dite_eq_right (fun he => hj.ne he.1),dite_eq_right (fun he => hj.ne he.1)]

theorem waiting_transition (h : CoversLayer A (j+1) (box N))
    (hr : ∀ i y, L.Regular i y) (hs : Stop.sites A j = ∅)
    (z : ↥L.nodes → B) (x : Word B (combine N m)) :
    waiting q K ha g j z x =
      (transition (N := N) (K j) x).mean (waiting q K ha g (j+1) z) := by
  rw [waiting_next q K ha g h (hr _) child_in,freeze_unused hs]
  rfl

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
