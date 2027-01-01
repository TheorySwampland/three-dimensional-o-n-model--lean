module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Bound

/-! The same real neighborhood works for every bounded
argument and every member of the array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open scoped NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {ι : Type} {B C : ℝ} {n : ℕ} {i : ι}

variable {M : ℕ} {b D γ L s r : ℝ} {d : Data E F}
    {P : AddSubgroup E} {Q : AddSubgroup F}

variable {seed : ι → ℝ → F → E} {step : ℝ → E → E}



theorem Cover.near [CompleteSpace F] {f : ι → ℝ → E → F}
    (p : Cover f) (K : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x : Sheet ι E, ‖x‖ ≤ K * ‖t‖ →
      ∀ i, parallel f t x i = f i t (x i) := by
  obtain ⟨s,hs,h⟩ := Metric.mem_nhds_iff.mp p.represents
  have hu : Tendsto (fun t : ℝ => K*‖t‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0:ℝ)).const_mul K
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hs,hu.eventually (gt_mem_nhds hs)] with t ht hu
  intro x hx
  refine (h (show (t,x) ∈ Metric.ball 0 s from ?_)).2
  rw [Metric.mem_ball,dist_zero_right] at ht ⊢
  rw [Prod.norm_def]
  exact max_lt ht (hx.trans_lt hu)

namespace Common

variable [CompleteSpace E] (p : Common M C b D γ L s r d seed step)

structure Reads (p : Common M C b D γ L s r d seed step) (t : ℝ) : Prop where
  disk : (t:ℂ) ∈ Metric.ball (0:ℂ) s
  first : ∀ m i, p.activity m t i 0 = seed i t (p.input m t i)
  next : ∀ m i j, m j = true → p.activity m t i (j+1) = step t (p.activity m t i j)

theorem reads : ∀ᶠ t in 𝓝 (0:ℝ), p.Reads t := by
  filter_upwards [p.disk,p.first.near (size C L),p.later.near (size C L)] with t ht hf hg
  refine ⟨ht,fun m i => ?_,fun m i j hj => ?_⟩
  · change p.curve.activity m t 0 i = _
    rw [p.curve.first ht m]
    exact hf _ (p.input_bound ht m) i
  change p.curve.activity m t (j+1) i = _
  rw [p.curve.step_eq ht m j hj]
  exact hg _ (p.common_le ht m j) i

end Common


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
