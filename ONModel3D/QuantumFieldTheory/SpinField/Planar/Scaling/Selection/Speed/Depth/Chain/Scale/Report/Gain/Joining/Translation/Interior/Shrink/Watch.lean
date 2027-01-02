module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Zone

/-! Use the stationary reader's genuine inner support to watch a complete daughter word in the smaller region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Critical Reference MeasureTheory Network Network.Flow
open Experiment.Reading (groupedReader)
open Shield.Zoom (Watches)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Precision.Chart.Child (inside inside_lt)
open Acceleration.Support (Fiber)
open Shield.Spectator.Placed (Outside)
open Shield.Spectator.Free (Clear data rescale stretch stretch_mul)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {V Y : Finset Site}
    {u u₁ r a : ℝ} {m ℓ : ℕ} {W : Reader A}

set_option maxHeartbeats 800000

open Selection.Letter.Packet.Field (Inside)
open Selection.Letter.Packet.Sensor (D)
open Recovery.Smooth.Exterior (information core)
open Recovery.Strong.Magnetic (info)

variable {Δ : ℝ}

theorem grouped_inside (hw : Inside W a) (ha : a ≤ u) (m : ℕ) (Δ : ℝ) :
    Inside (groupedReader W Δ m) (Precision.Chart.Child.inside m u) := by
  intro y
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  suffices ht : @Measurable (Field 2) (Field 2) (information (core (Precision.Chart.Child.inside m u)))
      (information (core a)) (fun ω => (D Δ m ω).comp (Reference.translate i.val))
      from (hw (y i)).comp ht
  unfold information
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := information (core (Precision.Chart.Child.inside m u))
  apply Measurable.of_eval
  intro f
  refine Measurable.const_mul (Recovery.Smooth.Exterior.evaluate (U := core (Precision.Chart.Child.inside m u))
    (f := Dilation.pull (Recovery.Letter.Restart.wide m) (Reference.translate i.val f.val)) ?_) _
  intro x hx
  change f.val ((width m : ℝ) • x - embed i.val) = 0
  refine f.property _ ?_
  change ¬ ‖(width m:ℝ) • x - embed i.val‖ ≤ a
  intro h
  apply hx
  change ‖x‖ ≤ Precision.Chart.Child.inside m u
  have hp : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
  have ht := norm_le_norm_sub_add ((width m:ℝ) • x) (embed i.val)
  rw [norm_smul_of_nonneg hp.le,embed_norm] at ht
  rw [Precision.Chart.Child.inside,le_div_iff₀ hp,mul_comm]
  exact ht.trans ((add_le_add (h.trans ha) (mem_box_norm.mp i.property)).trans_eq (add_comm ..))

theorem watch_zone (hw : Inside W a) (ha : a ≤ u) (m : ℕ) (Δ : ℝ) (V : Finset Site) :
    Watches (groupedReader W Δ m).sensor V (zone m u V) := by
  intro i hi b
  suffices ht : @Measurable (Field 2) (Field 2) (info (zone m u V))
      (information (core (Precision.Chart.Child.inside m u))) (fun ω => ω.comp (Reference.translate i))
      from (grouped_inside hw ha m Δ b).comp ht
  unfold information
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info (zone m u V)
  refine Measurable.of_eval fun g => ?_
  have hs : tsupport ⇑(Reference.translate i g.val) ⊆ Metric.closedBall (embed i) (Precision.Chart.Child.inside m u) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall,dist_eq_norm]
    by_contra hn
    exact hx (g.property (x-embed i) hn)
  have hc : HasCompactSupport ⇑(Reference.translate i g.val) :=
    (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) hs
  exact Recovery.Strong.Magnetic.evaluate hc (fun x hx =>
    ⟨i,hi,by simpa only [Metric.mem_closedBall,dist_eq_norm] using hs hx⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
