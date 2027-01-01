module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Window

/-! Reading the parent and then any one of its children yields
the exact scale and center of that item in the joint diagram. -/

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

local notation "M" => chartLayout ℓ hV hd hp hb

theorem joint_center (i : Fin V.card) (j : Fin (box m).card) :
    (together M (Chart.Child.layout ℓ G hu (indices m).toEmbedding)).center (finProdFinEquiv (i,j)) =
      Letter.Period.Magnetic.Report.center (parent hV i) +
        (Recovery.Letter.Bump.mesh N).val • Letter.Period.Magnetic.Report.center (indices m j) := by
  simp only [together,position,Equiv.symm_apply_apply]
  change _ + (dilation F ℓ N).val • (r₀ • Letter.Period.Magnetic.Report.center (indices m j)) = _
  rw [smul_smul,dilation_mul]
  rfl

theorem joint_scale (i : Fin V.card) (j : Fin (box m).card) :
    (together M (Chart.Child.layout ℓ G hu (indices m).toEmbedding)).scale (finProdFinEquiv (i,j)) =
      Recovery.Letter.Bump.mesh N * Recovery.Letter.Bump.mesh m := by
  simp only [together,size,Equiv.symm_apply_apply]
  apply Subtype.ext
  change (dilation F ℓ N).val * (r₀ * (Letter.Period.Magnetic.Report.tile F m 0).val) =
    (Recovery.Letter.Bump.mesh N).val * (Recovery.Letter.Bump.mesh m).val
  rw [← mul_assoc,dilation_mul,Letter.Period.Magnetic.Report.tile_zero]
  rfl

include hμ in
theorem joint_view (i : Fin V.card) (j : Fin (box m).card) :
    View μ Δ ((together M (Chart.Child.layout ℓ G hu (indices m).toEmbedding)).scale (finProdFinEquiv (i,j)))
      ((together M (Chart.Child.layout ℓ G hu (indices m).toEmbedding)).center (finProdFinEquiv (i,j)))
      (fun ω => child Δ m (child Δ N ω (V.equivFin.symm i).val) (indices m j).val) := by
  rw [joint_scale,joint_center]
  exact Visit.cell hμ (chart_view hμ (parent hV i)) (indices m j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
