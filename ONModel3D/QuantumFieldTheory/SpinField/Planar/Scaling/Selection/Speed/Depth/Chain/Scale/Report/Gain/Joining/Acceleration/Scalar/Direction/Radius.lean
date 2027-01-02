module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction.Patch

/-! A single positive radius leaves enough room for every projected approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction

open Filter Metric
open scoped Classical Topology NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {E F B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V I : Type} {C b D γ L s r K : ℝ} {M : ℕ}

set_option maxHeartbeats 900000

theorem radius {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
    {curve : ℂ → Data V U} {start : ℂ → U → V} {advance : ℂ → ℕ → V → V}
    (p : Patch M C b D γ L s r curve start advance) {a : ℝ} (ha : 0 < a) :
    ∃ s' r', 0 < s' ∧ s' ≤ s ∧ s' ≤ a ∧ r' ≤ r ∧ r' < a ∧
      ∀ t ∈ ball (0:ℂ) s', 2*(price C L*‖t‖) ≤ r' := by
  have h : Tendsto (fun t : ℂ => 2*(price C L*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.tendsto (0:ℂ)).const_mul (price C L)).const_mul 2
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (h.eventually_le_const (half_pos ha))
  let ε := min s (min δ a)
  have hs : ε ≤ s := min_le_left ..
  have hd : ε ≤ δ := (min_le_right ..).trans (min_le_left ..)
  refine ⟨ε,min r (a/2),lt_min p.positive (lt_min hδ ha),hs,
    (min_le_right ..).trans (min_le_right ..),min_le_left ..,
    (min_le_right ..).trans_lt (half_lt_self ha),fun t ht => ?_⟩
  exact le_min (p.trial _ (ball_subset_ball hs ht)).room (he (ball_subset_ball hd ht))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction
end
