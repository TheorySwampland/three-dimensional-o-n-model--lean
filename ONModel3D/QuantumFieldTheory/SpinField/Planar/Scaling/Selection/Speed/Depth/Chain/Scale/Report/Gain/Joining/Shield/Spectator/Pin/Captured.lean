module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Held
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Mount

/-! The actual zero-time tensor of mounted marked letters realizes the signed grouped sensor, with no additional mark or aperture factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

open Network Network.Flow Critical NonGaussian MeasureTheory Finset
open QFTInfra.Foundation (Point)
open Reference (Reader)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Recovery.Letter (Word)
open Equator.Rigid (normalizedLaw)
open Network.Mobius.Table (Mesh)
open Network.Eliminate (low)
open Letter.Period.Magnetic.Report (Grading)
open Acceleration.Support (Fiber toSlot)
open Slot (Mass Local shrinkBy)
open Placed (Span)
open Precision
open Precision.Chart.Child (packed packed_lt)
open Experiment.Reading (groupedReader)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p₀ d u σ u₁ c D H q : ℝ} [FiniteDimensional ℝ (low Q Δ p₀)]
    {θ η : Wide} {X : Calibration.High.Supply κ Q Δ p₀ d u η}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {M : Mesh ν S p Q 1}
    {b : Mark.Book κ} {j ℓ : ℕ} {V Y : Finset Site}
    {A : Type} [Fintype A] {U : A → Mass X.F u} {T : Reader A}
    {O : Set (Point 2)} {z : Field 2 → ℝ}
    (he : X.F.ends = b.ends) (h : Free.Certificate hν M X D H q c)
    (hr : Acts (m := j) X σ θ U T) (G : Grading X.F j)
    (w : Fiber X.F u₁ (Slot.scale X.F ℓ).val Y)
local notation "s₀" => Precision.Chart.Child.inside j u
local notation "r₀" => Subtype.val (Slot.scale X.F ℓ)
local notation "w₀" => Subtype.val (Free.rescale w)
open Translation.Reversal
open Translation.Reversal.Monomial (Frozen frozen frozenPrice)
open Acceleration.Start
open Letter.Period.Magnetic (N)
local notation "v₀" => (r₀ * s₀)

open Frontier.Letter.Activation.Route.Band (mounted)

include he h hr in
theorem captured {Z : ℝ → A → Mass X.F u} (h₀ : Z 0 = U)
    (ho : Contains V s₀ O) (hx : Shields X.F s₀ V w₀)
    (hc : Free.Clear X.F.ratio.val (Free.data w₀) O)
    (hz : Free.Measures hν M X D H q O ℓ w.val z)
    (p₁ : ↥V → Word A j) (f : Table.Map (Frozen X.F v₀ r₀ V))
    (hf : ∀ y, frozenPrice θ y * f y =
      Flow.value X.F.cost X.F.period_pos X.o η.width (Monomial.join w.val y)) :
    N.eval _ (frozen (fun i : ↥V =>
      mounted ℓ G X.h.upper X.valid.fit.one θ Z (p₁ i) i.val 0)) f =
      X.m.a ^ Flow.count w.val.2 *
        Zoom.signedMass (groupedReader T Δ j).sensor (normalizedLaw Q) V z p₁ := by
  simp only [mounted,h₀]
  exact held he h hr G w ho hx hc hz p₁ f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
