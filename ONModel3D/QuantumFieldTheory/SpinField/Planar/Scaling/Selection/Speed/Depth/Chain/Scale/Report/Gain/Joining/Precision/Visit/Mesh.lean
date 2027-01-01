module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Assign

/-! Place all microscopic cells with a common scale ratio.
The half-width of each occupied cell is exactly half a mesh unit. -/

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
open Recovery.Letter.Bump (mesh)
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center_gap)
open Network.Flow.Slot (scale)
variable {N : ℕ} (hV : V ⊆ box N) (hd : (Recovery.Letter.Bump.mesh N).val ≤ (scale F ℓ).val)
    (hp : ∃ p : ℤ, (Recovery.Letter.Bump.mesh N).val = F.period^p)
    (hb : ∀ x : ↥V, ‖Letter.Period.Magnetic.Report.center (m := N)
      ⟨x.val,hV x.property⟩‖ + (Recovery.Letter.Bump.mesh N).val / 2 ≤ v)

def parent (i : Fin V.card) : Grid N :=
  ⟨(V.equivFin.symm i).val,hV (V.equivFin.symm i).property⟩

theorem parent_injective : Function.Injective (parent hV) :=
  fun _ _ he => V.equivFin.symm.injective (Subtype.ext (congrArg (fun i : Grid N => i.val) he))

def dilation (F : Frame κ) (ℓ N : ℕ) : Spacing :=
  ⟨(Recovery.Letter.Bump.mesh N).val / (Slot.scale F ℓ).val,
    div_pos (Recovery.Letter.Bump.mesh N).property (Slot.scale F ℓ).property⟩

theorem dilation_mul (F : Frame κ) (ℓ N : ℕ) :
    (dilation F ℓ N).val * (Slot.scale F ℓ).val = (Recovery.Letter.Bump.mesh N).val :=
  div_mul_cancel₀ _ (Slot.scale F ℓ).property.ne'

theorem dilation_width (F : Frame κ) (ℓ N : ℕ) :
    (dilation F ℓ N).val * ((Slot.scale F ℓ).val / 2) =
      (Recovery.Letter.Bump.mesh N).val / 2 := by rw [← mul_div_assoc,dilation_mul]

include hp in
theorem dilation_tuned : ∃ p : ℤ, (dilation F ℓ N).val = F.period^p := by
  obtain ⟨p,hp⟩ := hp
  refine ⟨p-(-((F.long*ℓ:ℕ):ℤ)),?_⟩
  rw [zpow_sub₀ F.period_pos.ne',← Slot.scale_lattice,← hp]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
