module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Packed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Component

/-! Return the exact grouped field readout to its original scale. The aperture is the strict packed aperture all the way through this equality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

open Network Network.Flow Finset
open Precision
open Placed (Keeps Observes flatten_table)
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
variable {V : Finset Site} {ℓ N : ℕ}
local notation "r₀" => Subtype.val (Slot.scale F ℓ)
open Precision.Chart.Child (indices word packed packed_lt)
open Recovery.Letter (Word)
open Letter.Period.Magnetic.Report (Grading)
variable (G : Grading F m)


open Placed (Span field field_measurable)
open Experiment.Reading (groupedReader)
local notation "s₀" => Precision.Chart.Child.inside m u

variable (H₀ : Span F ℓ V N)

theorem aperture (ℓ : ℕ) (F : Frame κ) (m : ℕ) (hu : u < 1/2) :
    (Slot.scale F ℓ).val * Precision.Chart.Child.inside m u < 1/2 :=
  (packed_lt ℓ hu).trans_le (div_le_div_of_nonneg_right (Slot.scale_le_one ..) two_pos.le)

include hi hμ in
set_option maxHeartbeats 1100000 in
theorem field_read (R : Mass F (3/8) →L[ℝ] ℝ)
    (hR : Keeps hA (by norm_num) θ o (perimeter F N s₀ V) R)
    (hy : Observes θ hA hu R (perimeter F N s₀ V) Δ μ Y U
      (fun ω => Z (Letter.Packet.Sensor.D Δ N ω)))
    (hZ : Measurable Z) (x : ↥V → Word A m) :
    R ((tighten H₀.layout (packed_lt (m := m) ℓ hu).le).product θ hA
      (aperture ℓ F m hu) (fun i => toSlot r₀
        (packed ℓ G hu hA θ Y (x (V.equivFin.symm i))))) =
      ∫ ω, field Δ m U x ω * Z ω ∂μ.toMeasure := by
  let f := fun (z : ↥V) (a : Letter.Period.Magnetic.Packing.Grid m) (ω : Field 2) =>
    child Δ m (child Δ N ω z.val) a.val
  have h := packed_field θ hA hu R o (by norm_num) hi hR ℓ _ (aperture ℓ F m hu) G
    (fits H₀ hu) hy x f
    (joint_view hμ hu ℓ G H₀.subset H₀.small H₀.period H₀.border)
  let t := fun ω => field Δ m U x ω * Z ω
  have ht : Measurable t := (field_measurable ..).mul hZ
  have he := Letter.Packet.Sensor.preserving hμ N
  exact h.trans ((integral_map he.measurable.aemeasurable ht.aestronglyMeasurable).symm.trans
    (congrArg (fun ρ => ∫ ω, t ω ∂ρ) he.map_eq))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
