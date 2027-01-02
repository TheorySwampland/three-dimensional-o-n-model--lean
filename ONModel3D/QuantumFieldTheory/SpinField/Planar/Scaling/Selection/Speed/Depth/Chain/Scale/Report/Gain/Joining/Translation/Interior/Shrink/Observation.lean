module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Capture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Reset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Chart

/-! The actual initial value of the moving chart is the selected grouped sensor at every admissible seen set. -/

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


set_option maxHeartbeats 1800000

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

open Acceleration.Support (Carrier unit point)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Invariant)

set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096

variable {β : Wide} (hu : u₁ ≤ 1) (hl : (Slot.scale X.F ℓ).val / 2 ≤ u₁) (hM : M ⊆ L)
    (z : ℝ → Table.Map X.F.Tone) (h₀ : z 0 = X.F.slice X.o η.width)
    (hz : AnalyticAt ℝ z 0) (hβ : β.val ≤ χ.val) (hη : η.val ≤ β.val)

local notation "chart₀" => frozenChart X.valid.fit.one hu X.o z
local notation "w₀" => unit X.F u₁ r₀ L

include h he hk hr hZ hg hl hM h₀ hz hη in
theorem capture_chart (J : Finset ↥M) (hd : Disjoint (unassigned M J) Y) (hy : Y ⊆ L)
    (w : Fiber X.F u₁ r₀ Y) :
    N.eval _ (frozen (unfilled J (fun i : ↥M =>
      mounted ℓ G X.h.upper X.valid.fit.one χ Z (x i) i.val 0)))
      (chart₀ (unassigned M J) v₀ hβ (enlarge hy w) η 0) =
      B J (enlarge hy w) (x ∘ place M J) := by
  refine capture h he hk hr G hZ hg x J hd hy w _ fun y => ?_
  exact frozenChart_zero X.valid.fit.one hu X.o z hβ (enlarge hy w) h₀ hz hη y
    (join_carrier (Slot.scale X.F ℓ).property hl (probe_room hg) hd.symm
      (union_subset hy (sdiff_subset.trans hM)) w.property y)

include hr in
theorem capture_invariant :
    Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant X.F value₀ := by
  rw [X.stable η,← X.stable χ]
  exact hr.1.fixed

include h he hk hr hZ hg hl hM h₀ hz hη in
theorem capture_reset (hd : Disjoint M Y) (hy : Y ⊆ L) (w : Fiber X.F u₁ r₀ Y) :
    N.eval _ (frozen (fun i : ↥M =>
      mounted ℓ G X.h.upper X.valid.fit.one χ Z (x i) i.val 0)) (chart₀ M v₀ hβ (enlarge hy w) η 0) =
      B ∅ (enlarge hy w) (x ∘ place M ∅) := by
  have hh : Disjoint (unassigned M ∅) Y := hd.mono_left sdiff_subset
  rw [← capture_chart h he hk hr G hZ hg x hu hl hM z h₀ hz hβ hη ∅ hh hy w]
  refine reset_pair (χ := χ) (Slot.scale X.F ℓ).property hl (probe_room hg) hd.symm (union_subset hy hM)
    w.property (capture_invariant hr) ?_ ?_
  · exact fun y => frozenChart_zero X.valid.fit.one hu X.o z hβ (enlarge hy w) h₀ hz hη y
      (join_carrier (Slot.scale X.F ℓ).property hl (probe_room hg) hd.symm (union_subset hy hM) w.property y)
  exact fun y => frozenChart_zero X.valid.fit.one hu X.o z hβ (enlarge hy w) h₀ hz hη y
    (join_carrier (Slot.scale X.F ℓ).property hl (probe_room hg) hh.symm
      (union_subset hy (sdiff_subset.trans hM)) w.property y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
