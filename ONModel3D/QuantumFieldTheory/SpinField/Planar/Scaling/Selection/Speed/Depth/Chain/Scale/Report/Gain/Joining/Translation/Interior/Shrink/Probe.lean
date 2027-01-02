module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Watch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Nest
import Mathlib.Tactic.Linarith

/-! Choose one family of pin responses for all seen sets. At each legal entrance the selected density has the separation needed by the physical reading. -/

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
    (h : Certificate hν b X D H q c) (hw : Inside W a) (ha : a < 1/2)

set_option maxHeartbeats 1000000

open Scaling.Selection.Letter.Period.Magnetic.Report (mesh_pos)

theorem inside_le (ha : u ≤ a) : Precision.Chart.Child.inside m u ≤ Precision.Chart.Child.inside m a :=
  div_le_div_of_nonneg_right (add_le_add le_rfl ha) (mesh_pos m).le

theorem probe_room (h₀ : u₁ + (Slot.scale X.F ℓ).val * Precision.Chart.Child.inside m (max u a) < (Slot.scale X.F ℓ).val) :
    u₁ + (Slot.scale X.F ℓ).val * Precision.Chart.Child.inside m u < (Slot.scale X.F ℓ).val :=
  lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left (inside_le (le_max_left ..))
    (Slot.scale X.F ℓ).property.le)) h₀

theorem probe_near (i : Site) (hi : i ∈ V) (x : Point 2)
    (hx : ‖x - embed i‖ ≤ Precision.Chart.Child.inside m u) : x ∈ zone m (max u a) V :=
  ⟨i,hi,hx.trans (inside_le (le_max_left ..))⟩

include h hw in
theorem probes [Nonempty A] (M L : Finset Site) (ℓ m : ℕ) (u₁ : ℝ) :
    ∃ B : Responses X.F u₁ (Slot.scale X.F ℓ).val L M (Word A m),
      SignedPins (groupedReader W Δ m).sensor (normalizedLaw Q) c B ∧
      ∀ J w, ∃ f, Measures hν b X D H q (zone m (max u a) (unassigned M J)) ℓ w.val f ∧
        ∀ y, B J w y = X.m.a ^ Flow.count w.val.2 *
          signedMass (groupedReader W Δ m).sensor (normalizedLaw Q) (unassigned M J) f y := by
  obtain ⟨B,hB,he⟩ := h.pins (I := M) (fun J => zone m (max u a) (unassigned M J))
    (fun J => watch_zone hw (le_max_right ..) m Δ (unassigned M J)) ℓ u₁ L
  exact ⟨B,hB,fun J w => (he J w).2⟩

variable {B : Responses X.F u₁ (Slot.scale X.F ℓ).val L M (Word A m)}
    (he : ∀ J w, ∃ f, Measures hν b X D H q (zone m (max u a) (unassigned M J)) ℓ w.val f ∧
      ∀ y, B J w y = X.m.a ^ Flow.count w.val.2 *
        signedMass (groupedReader W Δ m).sensor (normalizedLaw Q) (unassigned M J) f y)

include he in
theorem tested_probe (h₀ : u₁ + (Slot.scale X.F ℓ).val * Precision.Chart.Child.inside m (max u a) < (Slot.scale X.F ℓ).val)
    (J : Finset ↥M) (hd : Disjoint (unassigned M J) Y) (hy : Y ⊆ L)
    (w : Fiber X.F u₁ (Slot.scale X.F ℓ).val Y) :
    ∃ f, Measures hν b X D H q (zone m (max u a) (unassigned M J)) ℓ w.val f ∧
      Clear X.F.ratio.val (data (rescale w).val) (zone m (max u a) (unassigned M J)) ∧
      (∀ i : ↥(unassigned M J), ∀ z ∈ nodes (rescale w).val,
        Precision.Chart.Child.inside m u + X.F.protect * z.last X.F.ratio.val < ‖z.center - embed i.val‖) ∧
      ∀ y, B J (enlarge hy w) y = X.m.a ^ Flow.count w.val.2 *
        signedMass (groupedReader W Δ m).sensor (normalizedLaw Q) (unassigned M J) f y := by
  obtain ⟨f,hf,hf'⟩ := he J (enlarge hy w)
  have hA : 4 ≤ X.F.protect := (by norm_num : (4:ℝ) ≤ 4096).trans X.valid.fit.protect
  exact ⟨f,hf,zone_clear hd h₀ hA w,shield hd (probe_room h₀) w,hf'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
