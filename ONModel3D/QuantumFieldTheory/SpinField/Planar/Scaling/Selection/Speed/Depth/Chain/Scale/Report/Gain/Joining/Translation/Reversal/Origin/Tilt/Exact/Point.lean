module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Exact.Density

/-! Capture an arbitrary legal interior graph by the real field on the unchanged exterior and use the uniform bound before multiplying by the exterior tilt. -/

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
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

def observed (x : ↥M → Word A m) :=
  N.eval _ (frozen (fun i : ↥M =>
    mounted ℓ G X.h.upper X.valid.fit.one χ Z (x i) i.val 0)) (chart₀)

include h hk hr hZ hw hg hl hM hd h₀ hz hη in
theorem observed_bound (x : ↥M → Word A m) :
    |observed (Z := Z) G hu hy z hβ w x| ≤
      (Slot.price X.F β.val w.val * premium X.F X.m.a H ^ Flow.count w.val.2) *
        entries ((P₀).draw μ₀) M x := by
  obtain ⟨_,_,_,_,_,hv⟩ := h.measure (watch_zone hw (le_max_right u a) m Δ M) ℓ u₁ Y
  obtain ⟨f,hf,_⟩ := (hv w).2
  have hA : 4 ≤ X.F.protect := (by norm_num : (4:ℝ) ≤ 4096).trans X.valid.fit.protect
  have he := captured hk h hr G w hZ (probe_near (a:=a))
    (shield hd (probe_room hg) w) (zone_clear hd hg hA w) hf x (chart₀)
    (fun y => frozenChart_zero X.valid.fit.one hu X.o z hβ (enlarge hy w) h₀ hz hη y
      (join_carrier (Slot.scale X.F ℓ).property hl (probe_room hg) hd.symm
        (union_subset hy hM) w.property y))
  exact (congrArg abs he).trans_le (density (W := W) h w hf x β)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Exact
end
