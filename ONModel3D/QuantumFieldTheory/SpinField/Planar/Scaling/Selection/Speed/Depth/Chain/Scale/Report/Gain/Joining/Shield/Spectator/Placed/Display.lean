module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Chart

/-! A grouped letter is a product over the fine grid in its own parent only. The display keeps the exact set of occupied parents. -/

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
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hR : Keeps hA hv θ o D R) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r)
local notation "J" => Full.Child m S.r

open Precision.Visit (together flatten_word panel chartLayout joint_view)
open Acceleration.Support (Space toSlot toSingle)
open Precision.Chart.Child (Pass display display_at)
open Calibration.Gap.Array (aligned)
variable {V : Finset Site} (ℓ : ℕ)
    (W₀ : Layout F ((Slot.scale F ℓ).val/2) v V.card)
    (hs : (Slot.scale F ℓ).val/2 < 1/2)
local notation "r₀" => Subtype.val (Slot.scale F ℓ)
local notation "E₀" => Space F (r₀/2) r₀ {0}
open Precision.Chart.Child (indices word)
open Recovery.Letter (Word)
open Letter.Period.Magnetic.Report (Grading)
variable (G : Grading F m)


omit [Fintype A] in
include hR hi in
theorem display_word (hl : Avoid W₀ D) (Y : A → Mass F u) (x : ↥V → Word A m) :
    display ℓ θ hA hs W₀ R (fun i => word ℓ G hu hA θ Y (x i)) =
      R ((together W₀ (Chart.Child.layout ℓ G hu (indices m).toEmbedding)).product θ hA hu
        (Y ∘ flatten_word (panel x))) := by
  let T := Chart.Child.layout ℓ G hu (indices m).toEmbedding
  change R (W₀.product θ hA hs (fun i => toSlot r₀
    (toSingle r₀ (T.product θ hA hu (Y ∘ panel x i))))) = _
  simp only [Acceleration.Support.toSlot_single]
  exact flatten_table W₀ T θ hA hs R o hv hi hR hl Y (panel x) hu

include hR hi in
theorem display_field (hl : Avoid W₀ D) (hy : Observes θ hA hu R D Δ μ Y U Z)
    (x : ↥V → Word A m) (f : ↥V → Letter.Period.Magnetic.Packing.Grid m → Field 2 → Field 2)
    (hf : let T := together W₀ (Chart.Child.layout ℓ G hu (indices m).toEmbedding)
      ∀ i j, View μ Δ (T.scale (finProdFinEquiv (i,j))) (T.center (finProdFinEquiv (i,j)))
        (f (V.equivFin.symm i) (indices m j))) :
    display ℓ θ hA hs W₀ R (fun i => word ℓ G hu hA θ Y (x i)) =
      ∫ ω, (∏ z, ∏ a, (U.law (f z a ω)).mass (x z a)) * Z ω ∂μ.toMeasure := by
  let T := together W₀ (Chart.Child.layout ℓ G hu (indices m).toEmbedding)
  let w := fun l : Fin (V.card * (box m).card) =>
    f (V.equivFin.symm (finProdFinEquiv.symm l).1) (indices m (finProdFinEquiv.symm l).2)
  have hw (l) : View μ Δ (T.scale l) (T.center l) (w l) := by
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective l
    simpa only [w,Equiv.symm_apply_apply] using hf i j
  rw [display_word θ hA hu R o hv hi hR ℓ W₀ hs G hl Y,Function.comp_def,hy _ T (hl.together _) _ hw (flatten_word (panel x))]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [← finProdFinEquiv.prod_comp (fun l =>
    (U.law (w l ω)).mass (flatten_word (panel x) l)),Fintype.prod_prod_type]
  refine congrArg (· * Z ω) (Fintype.prod_equiv V.equivFin.symm _ _ fun i => ?_)
  exact Fintype.prod_equiv (indices m) _ _ fun j => by
    simp only [w,flatten_word,panel,Equiv.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
