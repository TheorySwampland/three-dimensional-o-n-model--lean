module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Rest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Captured

/-! The price of each legal tagged graph recovers exactly the simultaneous sensor response chosen for the remaining letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Critical Reference MeasureTheory Network Network.Flow NonGaussian
open Experiment.Reading (groupedReader)
open Shield.Zoom (Watches signedMass)
open Shield.Spectator.Free (Clear data rescale stretch stretch_mul Certificate Measures)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Precision.Chart.Child (inside inside_lt)
open Acceleration.Support (Fiber)
open Network.Flow.Mark.Tree (nodes)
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
    {V M Y L : Finset Site} {m ℓ : ℕ} {W : Reader A}
    (h : Certificate hν b X D H q c)


set_option maxHeartbeats 1000000

variable {B : Responses X.F u₁ (Slot.scale X.F ℓ).val L M (Word A m)}
    (he : ∀ J w, ∃ f, Measures hν b X D H q (zone m (max u a) (unassigned M J)) ℓ w.val f ∧
      ∀ y, B J w y = X.m.a ^ Flow.count w.val.2 *
        signedMass (groupedReader W Δ m).sensor (normalizedLaw Q) (unassigned M J) f y)

open Shield.Spectator.Pin (captured)
open Shield.Frontier.Letter.Activation.Route.Band (mounted)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Report (Grading)

variable {k : Network.Flow.Mark.Book κ} {σ : ℝ} {χ : Wide}
    {U : A → Slot.Mass X.F u} {Z : ℝ → A → Slot.Mass X.F u}
    (hk : X.F.ends = k.ends) (hr : Shield.Spectator.Pin.Acts (m := m) X σ χ U W)
    (G : Grading X.F m) (hZ : Z 0 = U)
    (hg : u₁ + (Slot.scale X.F ℓ).val * Precision.Chart.Child.inside m (max u a) <
      (Slot.scale X.F ℓ).val)
    (x : ↥M → Word A m)

local notation "r₀" => Subtype.val (Slot.scale X.F ℓ)
local notation "v₀" => (r₀ * Precision.Chart.Child.inside m u)
local notation "value₀" => Flow.value X.F.cost X.F.period_pos X.o η.width

include h he hk hr hZ hg in
theorem capture (J : Finset ↥M) (hd : Disjoint (unassigned M J) Y) (hy : Y ⊆ L)
    (w : Fiber X.F u₁ r₀ Y) (f : Table.Map (Frozen X.F v₀ r₀ (unassigned M J)))
    (hf : ∀ y, frozenPrice χ y * f y = value₀ (join w.val y)) :
    N.eval _ (frozen (unfilled J (fun i : ↥M =>
      mounted ℓ G X.h.upper X.valid.fit.one χ Z (x i) i.val 0))) f =
      B J (enlarge hy w) (x ∘ place M J) := by
  obtain ⟨v,hv,hc,hs,hy'⟩ := tested_probe he hg J hd hy w
  rw [hy']
  exact captured hk h hr G w hZ probe_near hs hc hv (x ∘ place M J) f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
