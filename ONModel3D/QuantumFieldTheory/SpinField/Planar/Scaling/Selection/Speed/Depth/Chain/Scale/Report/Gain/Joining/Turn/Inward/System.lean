module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Arms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Discounted

/-! The actual compensated body insertion is equivariant for every
support. Only the original magnetic price along an accumulating
set of real samples is needed at the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward

open Finset
open scoped Classical

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open QFTInfra.Foundation (Point)
open Network.Volume (Space)
open Recovery.Letter.Restart.Symmetry (Group3 Signed site point_linear point_linear_apply)
open Calibration.Symmetry
open Acceleration.Support (Fiber)
open Acceleration.Start.Local (region region_measurable)
open Stress.Fixed.Construction.Mesh.Root (nearest)
open scoped Classical

variable {κ : Type} {F : Frame κ} {X Y : Finset Site} {g : Group3}
    {u r U T b : ℝ} {η θ : Wide}

open Filter
open Acceleration.Start.Local (Placement Coefficients Row amplitude)
open Precision.Seed.Bare.Rooted (discounted discounted_run)
open scoped Topology NNReal

variable {c H M t : ℝ} {s : ℝ≥0} (hw : η.val < θ.val)
    (p : Placement F u r U T b) (hc : 1 ≤ c) (d : Coefficients F M)

theorem system (H : ℝ) (hd : ∀ j, Column.uniform F (d.arm j)) :
    Seed.Invariant (discounted hw p hc d H) := by
  intro g X Y e hx hy a _ _ j x y h f v hv
  rw [discounted_run,discounted_run,Row.discount_eval,Row.discount_eval,
    p.layer_eval,p.layer_eval]
  change Slot.price F a.val (Acceleration.Start.chart x).val *
      ((∑ i, d.arm j i * ∑' n, arm a T b hc x f i n) - d.vacuum j * scalar T b hc x f) =
    polarity g.2 (Acceleration.Start.chart x).val *
      (Slot.price F a.val (Acceleration.Start.chart y).val *
        ((∑ i, d.arm j i * ∑' n, arm a T b hc y v i n) - d.vacuum j * scalar T b hc y v))
  rw [mul_sub,mul_sub,mul_sub,arms e h hv p hc (hd j),
    mul_left_comm (Slot.price ..) (d.vacuum j),vacuum e h hv p hc,
    mul_left_comm (Slot.price ..) (d.vacuum j),mul_left_comm (polarity ..) (d.vacuum j)]

theorem body [Fintype κ] {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℝ}
    {f : ℝ → Coefficients.Values F}
    (hd : d.Taylor f s t) (ht : ‖t‖ < (s:ℝ))
    (hz : Tendsto z l (𝓝[≠] 0))
    (he : ∀ᶠ i in l, ∃ w, Experiment.Price.Fixed F w ∧ (f (z i)).1 = amplitude F w) :
    Seed.Invariant (discounted hw p hc d H) :=
  system hw p hc d H (Column.uniform_at hd ht hz he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward
end
