module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Tensor

/-! Use the same numbering as the physical word integral when
flattening the complete rectangular grid and its private levels. -/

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
open Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Initial (Moments reader_moments)
open Letter.Packet.Sensor (step)
variable {Y : A → Mass F u} {U : Reader A} {Z : Field 2 → ℝ}
    {w : Fin n → Field 2 → Field 2} (hw : ∀ i, View μ Δ (L.scale i) (L.center i) (w i))
    (o : F.Tables) (hv : v < 1/2)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hR : Respects θ o hA hv R) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r)
local notation "J" => Full.Child m S.r
open Acceleration.Support (Space toSlot toSingle)
open Chart.Child (Pass display display_at)
open Calibration.Gap.Array (aligned)
variable {V : Finset Site} (ℓ : ℕ)
    (D : Layout F ((Slot.scale F ℓ).val/2) v V.card)
    (hs : (Slot.scale F ℓ).val/2 < 1/2)
local notation "r₀" => Subtype.val (Slot.scale F ℓ)
local notation "E₀" => Space F (r₀/2) r₀ {0}
open Chart.Child (indices word)
open Recovery.Letter (Word)
open Letter.Period.Magnetic.Report (Grading)
variable (G : Grading F m)

def panel (x : ↥V → Word A m) (i : Fin V.card) (j : Fin (box m).card) :=
  x (V.equivFin.symm i) (indices m j)

omit [Fintype A] in
include hR hi in
theorem display_word (Y : A → Mass F u) (x : ↥V → Word A m) :
    display ℓ θ hA hs D R (fun i => word ℓ G hu hA θ Y (x i)) =
      R ((together D (Chart.Child.layout ℓ G hu (indices m).toEmbedding)).product θ hA hu
        (Y ∘ flatten_word (panel x))) := by
  let T := Chart.Child.layout ℓ G hu (indices m).toEmbedding
  change R (D.product θ hA hs (fun i => toSlot r₀
    (toSingle r₀ (T.product θ hA hu (Y ∘ panel x i))))) = _
  simp only [Acceleration.Support.toSlot_single]
  exact flatten_table D T θ hA hs R o hv hi hR Y (panel x) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
