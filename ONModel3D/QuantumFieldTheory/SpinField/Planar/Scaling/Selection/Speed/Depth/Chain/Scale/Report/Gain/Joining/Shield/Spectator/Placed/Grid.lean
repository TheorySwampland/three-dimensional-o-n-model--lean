module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Law

/-! Use only products placed clear of the spectator. The magnetic base law still applies at every such layout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Network Network.Flow Finset
open Precision
open Letter.Period.Magnetic (N)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ} {D : Set Item}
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
open Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Initial (Moments reader_moments)
open Letter.Packet.Sensor (step)
variable {Y : A → Mass F u} {U : Reader A} {Z : Field 2 → ℝ}
    {w : Fin n → Field 2 → Field 2} (hw : ∀ i, View μ Δ (L.scale i) (L.center i) (w i))
    (o : F.Tables) (hv : v < 1/2)

def Emits (D : Set Item) (Δ : ℝ) (E : Interaction.Kernel 2) (b : Block) :=
  ∀ {u : ℝ} {n : ℕ} (L : Layout F u v n), Avoid L D → ∀ x : Fin n → Slot.Local F u,
    Plain (L.assemble x).val → R (Slot.point θ (L.assemble x)) =
    integrate b (fun t => Mobius.Table.value E (encoded Δ (L.assemble x).val * t))

theorem on_grid (g : Letter.Period.Magnetic.Initial.Layout F u q)
    (h : Emits θ R D Δ E b) (hl : Avoid L D) :
    OnPoints g θ Δ L.scale L.center b (Mobius.Table.value E)
      (fun Y => R (L.product θ hA hu Y)) := by
  intro x hx
  dsimp only
  let w := fun j => g.graph (x j)
  have hp : Plain (L.assemble w).val :=
    stack_plain _ (fun j => placed_plain g (L.scale j) (L.center j) (hx j))
  rw [L.product_point,h L hl _ hp]
  have he : encoded Δ (L.assemble w).val = ∏ j, emit g Δ (L.scale j) (L.center j) (x j) := by
    have ht := encoded_stack Δ Frame.unit.2 (L.families w)
    rw [Visit.unit_shrink] at ht
    refine ht.trans (prod_congr rfl fun j _ => ?_)
    have hm : Frame.unit.2 * L.scale j = L.scale j := Subtype.ext (one_mul _)
    have hs : Frame.unit.2.val • L.center j = L.center j := one_smul ℝ _
    have ht' := encode_place g Δ Frame.unit.2 (L.scale j) (L.center j) (hx j)
    rw [hm,hs] at ht'
    exact ht'
  rw [he]

def Observes (D : Set Item) (Δ : ℝ) (μ : FieldLaw 2) (Y : A → Mass F u)
    (U : Reader A) (Z : Field 2 → ℝ) :=
  ∀ n : ℕ, ∀ L : Layout F u v n, Avoid L D → ∀ w : Fin n → Field 2 → Field 2,
    (∀ i, View μ Δ (L.scale i) (L.center i) (w i)) → ∀ a : Fin n → A,
      R (L.product θ hA hu (fun i => Y (a i))) =
        ∫ ω, (∏ i, (U.law (w i ω)).mass (a i)) * Z ω ∂μ.toMeasure

theorem measured {Y : A → Mass F u} {U : Reader A}
    (hw : Letter.Period.Magnetic.Initial.Admissible F θ Δ) (hr : Represents g θ Δ Y U)
    (hm : FirstZero.RegularLaw μ) (hs : Mobius.Table.Symmetric E)
    (hp : RepresentsCompactMoments μ E) (hb : b.compact)
    (ht : Tested R) (he : Emits θ R D Δ E b) :
    Observes θ hA hu R D Δ μ Y U b.value := by
  intro n L hL w hw' a
  have hf : Separate (F := F) (u := u) (n := n)
      (fun x => R (L.product θ hA hu x)) := by
    obtain ⟨t,ht⟩ := ht
    simp only [ht]
    exact fun y j => product_tested L θ hA hu y j t
  exact Letter.Period.Magnetic.Initial.Window.magnetic hw hr hm hs hp hb hf
    (on_grid L θ hA hu R g he hL) hw' a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
