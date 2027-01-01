module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Total

/-! The projected calibrated action and the full channel agree
in every slot, so a single generation of the graph iteration
advances the physical reader by exactly one step. -/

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

open Letter.Period.Magnetic.Report (vacuum)
variable (P : (A → Mass F u) →L[ℝ] A → Mass F u)

def Advances (K : Channel (width m) A) (P : (A → Mass F u) →L[ℝ] A → Mass F u) :=
  ∀ Y, (∑ a, Y a = vacuum F u θ) → P Y = Y →
    ∀ a, Same θ o hA hu (S.action P S.op.base Y a) (Full.update S K Y a)

include hi hR hμ hc hk in
theorem advance (ht : S.η = θ) (hy : Measures θ hA hu R Δ μ Y U Z)
    (hZ : Moments μ Z) (ha : Advances S θ hA hu o K P)
    (hs : ∑ a, Y a = vacuum F u θ) (hp : P Y = Y) :
    Measures θ hA hu R Δ μ (S.action P S.op.base Y) (step Δ K U) Z := by
  intro n L w hw a
  refine Eq.trans (hR _ _ (product L θ o hA hu hv hi
    (fun i => ha Y hs hp (a i)))) ?_
  exact transfer S hμ θ hA hu R o hv hi hR hc hk ht hy hZ _ L w hw a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
