module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift.Arm
import Mathlib.Tactic.Positivity

/-! Read the finite radial response after translation, normalized
by the inverse low action. The error tends to zero uniformly
in the displacement, even though translation on point masses
need not be continuous in the measure norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift

open Filter
open scoped Topology

open QFTInfra.Foundation (Point)
open Network.Flow Network.Flow.Slot Calibration.High

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : Panel h p H U)

local notation "E" => Mass F u

def read (z : Point 2) : U →L[ℝ] U := m.Q.comp ((move z).comp (packet m))

def sample (z : Point 2) (n : ℕ) : U →L[ℝ] U :=
  m.Q.comp ((move z).comp ((m.lift n).comp m.S))

def margin (C : ℝ) (x : U) (n : ℕ) := ‖m.Q‖ * (error m C n * ‖x‖)

theorem margin_zero (C : ℝ) (x : U) : Tendsto (margin m C x) atTop (𝓝 0) := by
  simpa only [zero_mul,mul_zero] using! ((error_limit m C).mul_const ‖x‖).const_mul ‖m.Q‖

variable [CompleteSpace H] {m} {C : ℝ} {L : ℕ → U ≃L[ℝ] U}
    (hm : ∀ n x, m.i (L n x) = (m.t^n) (m.i x))
    (hL : ∀ n x, ‖(L n).symm x‖ ≤ C*(m.α * (m.a*γ))^n * ‖x‖)
include hm hL

theorem uniform (z : Point 2) (n : ℕ) (x : U) :
    dist (sample m z n ((L n).symm x)) (read m z x) ≤ margin m C x n := by
  have he := restored_exact m (hm n) ((L n).symm x)
  rw [(L n).apply_symm_apply] at he
  rw [dist_eq_norm]
  change ‖m.Q (move z (m.lift n (m.S ((L n).symm x)))) - m.Q (move z (packet m x))‖ ≤ _
  rw [he,← map_sub,← map_sub]
  refine (m.Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact ((move z).le_of_opNorm_le (norm_le z) _).trans
    (by rw [one_mul]; exact restored_offset m (hL n) x)

theorem approaches (z : Point 2) (x : U) :
    Tendsto (fun n => sample m z n ((L n).symm x)) atTop (𝓝 (read m z x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(margin_zero m C x).eventually_lt_const hε] with n hn
  exact (uniform hm hL z n x).trans_lt hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift
end
