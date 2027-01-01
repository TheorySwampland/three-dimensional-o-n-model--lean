module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Attractor

/-! Read every update in its own subslots and preserve the same unoccupied region for the next refinement. -/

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
open Letter.Packet.Sensor (Approaches)
open Filter
open scoped Topology
open Letter.Period.Magnetic.Report (vacuum)
open Precision.Visit (read_children flatten_word viewed read_equal)
variable (P : (A → Mass F u) →L[ℝ] A → Mass F u)

omit [Fintype A] in
include hi hR in
theorem flatten_table (hl : Avoid L D) (Y : A → Mass F q) (x : Fin n → Fin k → A)
    (hq : q < 1/2) :
    R (L.product θ hA hu (fun i => H.product θ hA hq (Y ∘ x i))) =
      R ((Visit.together L H).product θ hA hq (Y ∘ flatten_word x)) := by
  have he := hR.flatten (hu := hu) hi hl H hq (Y ∘ flatten_word x)
  simpa only [Function.comp_def,flatten_word,Equiv.symm_apply_apply] using he

include hi hR hμ hw in
theorem read_law (hl : Avoid L D) (hy : Observes θ hA hu R D Δ μ Y U Z) (x : Fin n → J → A) :
    R (L.product θ hA hu (fun i => (Full.layout S).product θ hA hu (Y ∘ x i))) =
      ∫ ω, read_children S U w x ω * Z ω ∂μ.toMeasure := by
  rw [flatten_table L (Full.layout S) θ hA hu R o hv hi hR hl Y x hu,
    Function.comp_def,hy _ _ (hl.together _) _ (viewed L S hμ hw) (flatten_word x)]
  simp_rw [read_equal]

include hi hR hμ hc hk in
theorem transfer (ht : S.η = θ) (hy : Observes θ hA hu R D Δ μ Y U Z)
    (hZ : Moments μ Z) :
    Observes θ hA hu R D Δ μ (Full.update S K Y) (step Δ K U) Z := by
  intro n L hl w hw a
  rw [Visit.update_array L S θ hA hu R ht]
  let f := fun x : Fin n → J → A => ∏ i, Full.probability K (a i) (x i)
  have he := read_law L S hμ θ hA hu R hw o hv hi hR hl hy
  simp_rw [he,← integral_const_mul]
  rw [← integral_finsetSum _ (fun x _ =>
    (Visit.read_integrable L S hμ hw hZ U x).const_mul (f x))]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [Visit.conditional S hc hk,sum_mul,mul_assoc,f]

include hi hR hμ hc hk in
theorem advance (ht : S.η = θ) (hy : Observes θ hA hu R D Δ μ Y U Z)
    (hZ : Moments μ Z) (ha : Visit.Advances S θ hA hu o K P)
    (hs : ∑ a, Y a = vacuum F u θ) (hp : P Y = Y) :
    Observes θ hA hu R D Δ μ (S.action P S.op.base Y) (step Δ K U) Z := by
  intro n L hl w hw a
  refine Eq.trans (hR.replace hi hl (fun i => ha Y hs hp (a i))) ?_
  exact transfer S hμ θ hA hu R o hv hi hR hc hk ht hy hZ _ L hl w hw a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
