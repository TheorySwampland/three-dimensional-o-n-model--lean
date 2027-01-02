module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Remaining
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Observation

/-! Identify all remaining letters with the signed grouped reader on the given physical sample. The same unmodified chart and zero-time tuple work across every subset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Critical Reference MeasureTheory Network Network.Flow NonGaussian
open Experiment.Reading (groupedReader)
open Shield.Zoom (signedMass)
open Shield.Spectator.Free (Certificate Measures)
open Acceleration.Support (Fiber Carrier)
open Network.Mobius.Table (Mesh)
open Network.Eliminate (low)
open Equator.Rigid (normalizedLaw)
open Recovery.Letter (Word)
open Translation.Reversal.Monomial
  (Responses unassigned zone probe_room frozenChart frozenChart_zero capture_chart capture_invariant)
open Translation.Reversal.Origin (onChart)
open Scaling.Selection.Letter.Period.Magnetic.Report (Grading)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open scoped Classical Topology

variable {κ A : Type} [Fintype A]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hν : IsFreeBoundaryState betaChi ν}
    {Q : FieldLaw 2} {b : Network.Mobius.Table.Mesh ν S p Q 1} {Δ d l D H q c : ℝ}
    [FiniteDimensional ℝ (Network.Eliminate.low Q Δ l)]
    {η : Wide} {u u₁ a : ℝ} {X : Calibration.High.Supply κ Q Δ l d u η}
    {M L : Finset Site} {m ℓ : ℕ} {W : Reference.Reader A}
    (h : Certificate hν b X D H q c)
    {B : Responses X.F u₁ (Slot.scale X.F ℓ).val L M (Word A m)}
    (he : ∀ J w, ∃ f, Measures hν b X D H q (zone m (max u a) (unassigned M J)) ℓ w.val f ∧
      ∀ y, B J w y = X.m.a ^ Flow.count w.val.2 *
        signedMass (groupedReader W Δ m).sensor (normalizedLaw Q) (unassigned M J) f y)
    {k : Network.Flow.Mark.Book κ} {σ : ℝ} {χ β : Wide}
    {U : A → Slot.Mass X.F u} {Z : ℝ → A → Slot.Mass X.F u}
    (hk : X.F.ends = k.ends) (hr : Shield.Spectator.Pin.Acts (m := m) X σ χ U W)
    (G : Grading X.F m) (hZ : Z 0 = U)
    (hg : u₁ + (Slot.scale X.F ℓ).val * Precision.Chart.Child.inside m (max u a) <
      (Slot.scale X.F ℓ).val)
    (x : ↥M → Word A m)

local notation "r₀" => Subtype.val (Slot.scale X.F ℓ)
local notation "v₀" => (r₀ * Precision.Chart.Child.inside m u)
local notation "input" => fun i : (Subtype fun x => x ∈ M) =>
  Band.mounted ℓ G X.h.upper X.valid.fit.one χ Z (x i) i.val 0
local notation "value₀" => Flow.value X.F.cost X.F.period_pos X.o η.width

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096

include h he hk hr hZ hg in
theorem collected_signal (hM : M ⊆ L) (hu : r₀/2 ≤ u₁) (hu' : u₁ ≤ 1)
    (ha : η.val ≤ β.val) (hβ : β.val ≤ χ.val)
    {z : ℝ → Table.Map X.F.Tone} (h₀ : z 0 = X.F.slice X.o η.width)
    (hz : AnalyticAt ℝ z 0) :
    MeasuredPins β χ x B input (onChart X.valid.fit.one hu' r₀ L η β X.o z 0) := by
  have hi := capture_invariant hr
  have hf := chart_symmetric X.valid.fit.one hu' h₀ hz ha hi r₀ L
  refine ⟨hf,?_⟩
  intro J l' hn hl Y hd hy w hw
  let w' : Fiber X.F u₁ r₀ Y := ⟨w.val,hw⟩
  let T₀ := frozenChart X.valid.fit.one hu' X.o z (unassigned M J) v₀ hβ w η 0
  have hx := probe_room (X := X) hg
  have hr₀ := (Slot.scale X.F ℓ).property
  have hT := frozenChart_zero X.valid.fit.one hu' X.o z hβ w h₀ hz ha
    (V := unassigned M J) (v := v₀)
  refine (collected_value hr₀ hu hx hM hy hw hn hl hd hf T₀ ?_ hβ input).trans ?_
  · intro y hy'
    exact (hT y hy').trans (chart_at_zero X.valid.fit.one hu' h₀ hz ha ⟨_,hy'⟩).symm
  exact capture_chart h he hk hr G hZ hg x hu' hu hM z h₀ hz hβ ha J hd hy w'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
