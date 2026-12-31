module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Base
import Mathlib.Analysis.Normed.Operator.NNNorm

/-! Inverse compensation is unbounded on all measures. Truncate its
exponent and pass to the limit using normality tested against a
sequence of almost norming functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network Filter Letter.Period.Magnetic
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω]

private theorem test_norm (μ : N Ω) :
    ∃ f : Table.Map Ω, ‖f‖ ≤ 1 ∧ ‖μ‖ ≤ 2 * ‖N.eval Ω μ f‖ := by
  rcases (norm_nonneg μ).eq_or_lt with h|h
  · exact ⟨0,by simp,by rw [← h]; positivity⟩
  obtain ⟨f,hf,hh⟩ := (N.eval Ω μ).exists_lt_apply_of_lt_opNorm (half_lt_self h)
  change ‖μ‖ / 2 < ‖N.eval Ω μ f‖ at hh
  exact ⟨f,hf.le,by linarith only [hh]⟩

theorem recover_norm (P : ℕ → Table.Map Ω →L[ℝ] Table.Map Ω)
    (hp : ∀ n f, ‖P n f‖ ≤ ‖f‖) (he : ∀ x, ∀ᶠ n in atTop, ∀ f, P n f x = f x)
    (μ : N Ω) (v : ℕ → N Ω) (hv : ∀ n f, N.eval Ω (v n) f = N.eval Ω μ (P n f)) :
    Tendsto v atTop (𝓝 μ) := by
  choose f hf h using fun n => test_norm (v n - μ)
  let g := fun n => P n (f n) - f n
  have hb (n) : ‖g n‖ ≤ 1 + 1 := (norm_sub_le _ _).trans
    (add_le_add ((hp _ _).trans (hf n)) (hf n))
  have ht (x : Ω) : Tendsto (fun n => g n x) atTop (𝓝 ((0 : Table.Map Ω) x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he x] with n hn
    change (0:ℝ) = P n (f n) x - f n x
    exact (sub_eq_zero.mpr (hn _)).symm
  have hu := ((N.bounded_convergence μ hb ht).norm).const_mul 2
  rw [map_zero,norm_zero,mul_zero] at hu
  rw [← tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (h n).trans_eq ?_) hu
  rw [map_sub,_root_.sub_apply,hv]
  unfold g
  rw [map_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
