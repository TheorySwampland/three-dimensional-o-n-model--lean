module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Row

/-! The retained set needed by the exact current rule is fixed by the antichain. No realized word or later payment enters its definition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join

open Finset
open UniqueCFT.Report (Law)
open Shield.Frontier.Letter.Physical.TreeLaw
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Recovery.Layer.Band.Tree (child child_mem)
open Letter.Period.Magnetic.Packing (Grid)
open Calibration.Parent (Central address)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {m i j N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index} {V : Finset Site} {J : Finset (Grid m)}
    {B : Type} [Fintype B] (q : Law B) (K : Rules B m)
    (hA : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (g : (↥A → B) → ℝ)

set_option maxHeartbeats 800000

variable (U : ℕ → Finset Site)
    (hR : ∀ j < N, ∀ y, L.Regular (j+1) y)
    (hV : ∀ j ≤ N, CoversLayer A j (U j))
    (hU : ∀ j < N, ∀ x, x ∈ U j ↔ index 0 m x ∈ U (j+1))
    (hK : ∀ j < N, ∀ y ∈ U (j+1), Central J (K j y))
    (hN : ∀ a ∈ live A, a.val.1 ≤ N)

include hR hV hU hK hN

theorem waiting_required (hj : j ≤ N) (z : ↥L.nodes → B)
    {x y : ↥(U j) → B}
    (he : ∀ a : ↥(U j), a.val ∈ required J A j → x a = y a) :
    waiting q K hA g j z x = waiting q K hA g j z y := by
  rcases hj.eq_or_lt with rfl|hj
  · exact waiting_last q K hA g hN z he
  have h₁ := interest_sub (hV _ hj)
  refine waiting_core q K hA g (hR j hj) (fun y hy => hK j hj y (h₁ hy)) ?_ z he
  intro a d
  rw [hU j hj,mem_tile.mp (child_mem _ _ _)]
  exact h₁ a.property

theorem onward_required (hj : j < N) {Z : Finset Site}
    (hs : sites A j ⊆ Z) (z : ↥L.nodes → B)
    (w : ↥Z → B) (x y : ↥(U (j+1)) → B)
    (he : ∀ a : ↥(U (j+1)), a.val ∈ required J A (j+1) → x a = y a) :
    onward q K hA g hs z w x = onward q K hA g hs z w y :=
  waiting_required q K hA g U hR hV hU hK hN hj (captureWord hs z w) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
