module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Field.Action

/-! Move all ordinary child letters at the actual magnetic exponent, keeping the same disjoint marked graph at every depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic

open Network Network.Flow Finset Critical MeasureTheory
open Reference (Reader Channel)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested Moments product_tested Polynomial)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Recovery
open Letter.Packet.Sensor (step)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Slot (Mass)
open Shield.Spectator
open Shield.Spectator.Placed (Avoid Observes Keeps)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u q v Δ d σ : ℝ}
    {n m : ℕ} (L : Layout F u v n) (S : Step F u Δ σ m A Θ)
    {K : Reference.Channel (width m) A} {μ : FieldLaw 2} (hμ : Stress.ConformalLaw μ d)
    {D : Set Item} (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (R : Mass F v →L[ℝ] ℝ) {Y : A → Mass F u} {U : Reader A} {Z : Field 2 → ℝ}
    {w : Fin n → Field 2 → Field 2} (hw : ∀ i, View μ d (L.scale i) (L.center i) (w i))
    (o : F.Tables) (hv : v < 1/2) (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hR : Keeps hA hv θ o D R) (hc : Meet.Mixing.Interior K) (hk : S.weights.Realizes K S.mark S.r)

set_option maxHeartbeats 1400000

local notation "J" => Full.Child m S.r

include hi hR hμ hw in
theorem child_read (hl : Avoid L D) (hy : Observes θ hA hu R D d μ Y U Z)
    (x : Fin n → J → A) :
    R (L.product θ hA hu (fun i => (Full.layout S).product θ hA hu (Y ∘ x i))) =
      ∫ ω, Visit.atChild S d U w x ω * Z ω ∂μ.toMeasure := by
  rw [Placed.flatten_table L (Full.layout S) θ hA hu R o hv hi hR hl Y x hu,
    Function.comp_def,hy _ _ (hl.together _) _ (Visit.child_view L S hμ hw) (Visit.flatten_word x)]
  simp_rw [Visit.flattened]

open Letter.Period.Magnetic.Initial (reader_moments)

include hμ hw in
theorem square_child_integrable (hZ : MemLp Z 2 μ.toMeasure)
    (U : Reader A) (x : Fin n → J → A) :
    Integrable (fun ω => Visit.atChild S d U w x ω * Z ω) μ.toMeasure := by
  simp_rw [← Visit.flattened]
  exact (Moments.prod univ (X := fun l ω =>
    (U.law (Visit.childView S d w l ω)).mass (Visit.flatten_word x l))
    (fun l => (reader_moments μ U _).view (Visit.child_view L S hμ hw l).preserves)).square.integrable_mul
      hZ

include hi hR hμ hc hk in
theorem square_shifted_transfer (ht : S.η = θ) (hy : Observes θ hA hu R D d μ Y U Z)
    (hZ : MemLp Z 2 μ.toMeasure) :
    Observes θ hA hu R D d μ (Full.update S K Y) (step d K U) Z := by
  intro n L hl w hw a
  rw [Visit.update_array L S θ hA hu R ht]
  let f := fun x : Fin n → J → A => ∏ i, Full.probability K (a i) (x i)
  have he := child_read L S hμ θ hA hu R hw o hv hi hR hl hy
  simp_rw [he,← integral_const_mul]
  rw [← integral_finsetSum _ (fun x _ =>
    (square_child_integrable L S hμ hw hZ U x).const_mul (f x))]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [Visit.conditional_at S hc hk,sum_mul,mul_assoc,f]

include hi hR hμ hc hk in
theorem shifted_transfer (ht : S.η = θ) (hy : Observes θ hA hu R D d μ Y U Z)
    (hZ : Moments μ Z) :
    Observes θ hA hu R D d μ (Full.update S K Y) (step d K U) Z :=
  square_shifted_transfer S hμ θ hA hu R o hv hi hR hc hk ht hy hZ.square

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic
end
