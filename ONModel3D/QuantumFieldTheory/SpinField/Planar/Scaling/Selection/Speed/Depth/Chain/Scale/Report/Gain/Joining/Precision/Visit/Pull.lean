module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Chart

/-! Pull the original tilted word table through any preserving
field view. The exterior factors are evaluated on that same view. -/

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
open Experiment.Reading (groupedReader)
open Translation (Tilt)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {P : Reference.Sensor (Field 2) (Word A m)} {T : Tilt (Word A m)} {τ : ℝ}

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem measurable_external (P : Reference.Sensor (Field 2) (Word A m))
    (T : Tilt (Word A m)) (τ : ℝ) (V : Finset Site) :
    Measurable (Chart.external P T τ V) :=
  Finset.measurable_prod _ fun z _ =>
    Finset.measurable_sum _ fun w _ => (P.measurable z w).mul measurable_const

theorem pull (he : T.base = P.draw μ)
    (h : ∀ z ∈ V, ∀ ω, P.read ω z = (groupedReader U Δ m).sensor.read ω z)
    {G : Field 2 → Field 2} (hg : MeasurePreserving G μ.toMeasure μ.toMeasure)
    (x : ↥V → Word A m) :
    Chart.exposed T τ V x =
      ∫ ω, (∏ z : ↥V, ((groupedReader U Δ m).sensor.read
        (G ω) z.val).mass (x z)) * Chart.external P T τ V (G ω) ∂μ.toMeasure := by
  let f := fun ω => (∏ z : ↥V, (P.read ω z.val).mass (x z)) * Chart.external P T τ V ω
  have hm : Measurable f := (Finset.measurable_prod _
    (fun z _ => P.measurable z.val (x z))).mul (measurable_external _ _ _ _)
  have hi : (∫ ω, f ω ∂μ.toMeasure) = ∫ ω, f (G ω) ∂μ.toMeasure := by
    calc
      _ = (∫ ω, f ω ∂μ.toMeasure.map G) := by rw [hg.map_eq]
      _ = _ := integral_map hg.measurable.aemeasurable hm.aestronglyMeasurable
  rw [Chart.prior he]
  simp_rw [Chart.outside_value]
  refine hi.trans (integral_congr_ae (.of_forall fun ω => ?_))
  exact congrArg (· * Chart.external P T τ V (G ω))
    (prod_congr rfl fun z _ => by rw [h _ z.property])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
