module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Child

/-! Evaluate the ordinary items of a flattened placement with
the same compact spectator. The unit scaling cancels exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
    (L : Layout F u v n) (H : Layout F q u k)
open MeasureTheory Critical Reference
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Recovery
open Letter.Packet.Field (child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Stress.Multiple.Expansion.Window (placeTest_comp)
variable {m : ℕ} {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Channel (width m) A} {μ : FieldLaw 2}
    (hμ : Stress.ConformalLaw μ Δ)
open Letter.Period.Magnetic.Initial (Admissible Represents product_tested)
open Letter.Period.Magnetic.Initial.Window (OnPoints encoded integrate encode_place emit
  stack_plain encoded_stack placed_plain)
open Stress.Multiple.Expansion.Window (Block)
variable (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (R : Mass F v →L[ℝ] ℝ)
    {E : Interaction.Kernel 2} {b : Block}
    {g : Letter.Period.Magnetic.Initial.Layout F u q}

theorem unit_shrink (w : Flow.Family) : Slot.shrinkBy Frame.unit.2 w = w := by
  apply congrArg (Sigma.mk w.1)
  funext i
  exact Flow.scale_one one_pos (w.2 i)

def Emits (Δ : ℝ) (E : Interaction.Kernel 2) (b : Block) :=
  ∀ w : Slot.Local F v, Plain w.val → R (Slot.point θ w) =
    integrate b (fun t => Mobius.Table.value E (encoded Δ w.val * t))

theorem on_grid (g : Letter.Period.Magnetic.Initial.Layout F u q)
    (h : Emits θ R Δ E b) :
    OnPoints g θ Δ L.scale L.center b (Mobius.Table.value E)
      (fun Y => R (L.product θ hA hu Y)) := by
  intro x hx
  dsimp only
  let w := fun j => g.graph (x j)
  have hp : Plain (L.assemble w).val :=
    stack_plain _ (fun j => placed_plain g (L.scale j) (L.center j) (hx j))
  rw [L.product_point,h _ hp]
  have he : encoded Δ (L.assemble w).val = ∏ j, emit g Δ (L.scale j) (L.center j) (x j) := by
    have ht := encoded_stack Δ Frame.unit.2 (L.families w)
    rw [unit_shrink] at ht
    refine ht.trans (prod_congr rfl fun j _ => ?_)
    have hm : Frame.unit.2 * L.scale j = L.scale j := Subtype.ext (one_mul _)
    have hs : Frame.unit.2.val • L.center j = L.center j := one_smul ℝ _
    have ht' := encode_place g Δ Frame.unit.2 (L.scale j) (L.center j) (hx j)
    rw [hm,hs] at ht'
    exact ht'
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
