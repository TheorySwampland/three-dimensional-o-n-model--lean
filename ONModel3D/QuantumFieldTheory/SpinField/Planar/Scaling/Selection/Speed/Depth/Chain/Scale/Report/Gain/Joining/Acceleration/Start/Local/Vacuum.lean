module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Amplitude

/-! Compute the disconnected term on the empty exterior with exactly the
same arm coefficients and the same powers as in the inward insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open Network.Flow.Slot (Mass)
open Coefficients (Values)

variable [Fintype κ] {θ : Wide} (h : Slot.Room F u θ (F.ratio.val^3))
    (p : Slot.Placement F u) (o : F.Tables)

open Filter
open scoped Topology NNReal

set_option maxHeartbeats 550000 in
theorem vacuum_level (x : Table.Map F.Tone) (v : κ → ℝ) (n : ℕ) :
    Slot.pairing h.fit.one h.upper θ Flow.vacant o x (h.advance n (p.column θ v)) =
      ∑ i, (F.ratio.val^3)^(n+1) *
        Flow.value F.cost F.period_pos (F.put o θ.width x) θ.width
          (Flow.join Flow.vacant (Slot.arm F n (F.lowWord i))) * amplitude F v i := by
  rw [p.column_apply]
  simp only [map_sum,map_smul,h.advance_point,Slot.pairing_point,smul_eq_mul,
    amplitude_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ac_rfl

theorem vacuum_sum (x : Table.Map F.Tone) (v : κ → ℝ) :
    HasSum (fun n : ℕ => ∑ i, (F.ratio.val^3)^(n+1) *
        Flow.value F.cost F.period_pos (F.put o θ.width x) θ.width
          (Flow.join Flow.vacant (Slot.arm F n (F.lowWord i))) * (weights h p o x v).1 i)
      (weights h p o x v).2 := by
  have hs := (unitArms_sum h).mapL (ContinuousLinearMap.apply ℝ (Mass F u) (p.column θ v))
  exact (hs.mapL (Slot.pairing h.fit.one h.upper θ Flow.vacant o x)).congr_fun
    fun n => (vacuum_level h p o x v n).symm

theorem weights_moving {x : ℝ → Table.Map F.Tone} {v : ℝ → κ → ℝ}
    (hx : AnalyticAt ℝ x 0) (hv : AnalyticAt ℝ v 0) :
    ∃ M ≥ (1:ℝ), ∃ s > (0:ℝ≥0), ∀ᶠ t in 𝓝 (0:ℝ),
      ‖t‖ < (s : ℝ) ∧ ∃ d : Coefficients F M,
        d.Taylor (fun t => weights h p o (x t) (v t)) s t :=
  Coefficients.moving _ (weights_analytic h p o hx hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
