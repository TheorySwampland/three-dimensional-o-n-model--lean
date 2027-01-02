module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Exact.Premium
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Exact.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Observation

/-! A genuine density for the exterior graph gives a wordwise domination by the same sensor marginal. The extra price is charged per mark only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Exact

open Finset Critical Reference MeasureTheory Network Network.Flow NonGaussian
open Experiment.Reading (groupedReader)
open Shield.Zoom (Watches signedMass)
open Shield.Spectator.Free (Clear data rescale stretch stretch_mul Certificate Measures rescale_count)
open QFTInfra.Foundation (Point)
open Precision.Chart.Child (inside)
open Acceleration.Support (Fiber)
open Network.Mobius.Table (Mesh)
open Network.Eliminate (low)
open Equator.Rigid (normalizedLaw)
open Selection.Letter.Packet.Field (Inside)
open Recovery.Letter (Word)
open Shield.Frontier.Letter.Activation.Route.Trace (enlarge)
open scoped Classical

variable {κ A : Type} [Fintype A]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hν : IsFreeBoundaryState betaChi ν}
    {Q : FieldLaw 2} {b : Mesh ν S p Q 1} {Δ d l D H q c : ℝ}
    [FiniteDimensional ℝ (low Q Δ l)]
    {η : Wide} {u u₁ a : ℝ} {X : Calibration.High.Supply κ Q Δ l d u η}
    {M Y L : Finset Site} {m ℓ : ℕ} {W : Reader A}
    (h : Certificate hν b X D H q c)

open Shield.Spectator.Pin (captured)
open Shield.Frontier.Letter.Activation.Route.Band (mounted)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Report (Grading)
open Monomial (zone watch_zone probe_near zone_clear shield probe_room
  frozen frozenPrice Frozen frozenChart frozenChart_zero join_carrier)

variable {k : Network.Flow.Mark.Book κ} {σ : ℝ} {χ : Wide}
    {U : A → Slot.Mass X.F u} {Z : ℝ → A → Slot.Mass X.F u}
    (hk : X.F.ends = k.ends) (hr : Shield.Spectator.Pin.Acts (m := m) X σ χ U W)
    (G : Grading X.F m) (hZ : Z 0 = U) (hw : Inside W a)
    (hg : u₁ + (Slot.scale X.F ℓ).val * Precision.Chart.Child.inside m (max u a) <
      (Slot.scale X.F ℓ).val)

local notation "r₀" => Subtype.val (Slot.scale X.F ℓ)
local notation "v₀" => (r₀ * Precision.Chart.Child.inside m u)
local notation "P₀" => Reference.Reader.sensor (groupedReader W Δ m)
local notation "μ₀" => normalizedLaw Q
variable {β : Wide} (hu : u₁ ≤ 1) (hl : (Slot.scale X.F ℓ).val / 2 ≤ u₁)
    (hM : M ⊆ L) (hy : Y ⊆ L) (hd : Disjoint M Y)
    (z : ℝ → Table.Map X.F.Tone) (h₀ : z 0 = X.F.slice X.o η.width)
    (hz : AnalyticAt ℝ z 0) (hβ : β.val ≤ χ.val) (hη : η.val ≤ β.val)
    (w : Fiber X.F u₁ (Slot.scale X.F ℓ).val Y)

local notation "chart₀" => frozenChart X.valid.fit.one hu X.o z M v₀ hβ (enlarge hy w) η 0

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
include h in
theorem density [MeasurableSpace A] [MeasurableSingletonClass A]
    {O : Set (Point 2)} {f : Field 2 → ℝ} (hf : Measures hν b X D H q O ℓ w.val f)
    (x : ↥M → Word A m) (θ : Wide) :
    |X.m.a ^ Flow.count w.val.2 * signedMass P₀ μ₀ M f x| ≤
      (Slot.price X.F θ.val w.val * premium X.F X.m.a H ^ Flow.count w.val.2) *
        entries ((P₀).draw μ₀) M x := by
  have hx (ω) : |f ω| ≤ D^w.val.1 * H^Flow.count w.val.2 := by
    have hh := hf.2.1 ω
    rw [Flow.endpoints_form,Flow.marks_form] at hh
    change |f ω| ≤ D^w.val.1 * H^Flow.count (rescale w).val.2 at hh
    rwa [rescale_count] at hh
  rw [abs_mul,abs_of_nonneg (pow_nonneg h.rate.positive.le _)]
  refine (mul_le_mul_of_nonneg_left (signed_le P₀ μ₀ hx x)
    (pow_nonneg h.rate.positive.le _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (paid h.rate θ _) measureReal_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Exact
end
