module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Repeat

/-! Merge exactly the generations preceding the first stop. Each occurrence uses its own physical site and rule, without taking the infinite-volume limit. -/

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

set_option maxHeartbeats 850000 in
theorem waiting_merged (h : CoversLayer A (k+1) (box N))
    (hr : ∀ i y, L.Regular i y) (hs : ∀ j ≤ k, Stop.sites A j = ∅)
    (z : ↥L.nodes → B) (w : Site → B) :
    waiting q K ha g 0 z (L.leaf.restrict w) =
      (transition (N := N) (spatial K 0 k)
        ((box (combine N (extent m k))).restrict w)).mean (waiting q K ha g (k+1) z) := by
  induction k generalizing N with
  | zero =>
    have h₁ := h.previous hr (hs 0 le_rfl)
    rw [waiting_restrict q K ha g (first_layer A) h₁ z w]
    exact waiting_transition q K ha g h hr (hs 0 le_rfl) z _
  | succ k ih =>
    have h₁ := h.previous hr (hs (k+1) le_rfl)
    refine (ih h₁ (fun j hj => hs j (Nat.le_succ_of_le hj))).trans ?_
    have ht := transition_merge (N := N) (spatial K 0 k) (K (k+1)) w
    have hx := congrArg (fun p => p.mean (waiting q K ha g (k+1+1) z)) ht
    rw [Law.bind_mean] at hx
    rw [spatial,Nat.zero_add]
    refine Eq.trans ?_ hx.symm
    exact congrArg _ (funext fun x => waiting_transition q K ha g h hr (hs (k+1) le_rfl) z x)

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
