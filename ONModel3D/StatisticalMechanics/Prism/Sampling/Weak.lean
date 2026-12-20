module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! A common subsequence for all integrable tests on the imaginary axis,
as used in prism/sampling.md, lines 32–37. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter MeasureTheory
open scoped ENNReal Topology

theorem exists_subseq_integrals {u : ℕ → ℝ → ℂ} {C : ℝ}
    (hc : ∀ n, Continuous (u n)) (hb : ∀ n x, ‖u n x‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ψ : ℝ → ℂ, Integrable ψ → ∃ c : ℂ,
      Tendsto (fun n => ∫ x : ℝ, u (φ n) x * ψ x) atTop (𝓝 c) := by
  let E : Type := Lp ℂ 1 (volume : Measure ℝ)
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hu (n : ℕ) : MemLp (u n) ∞ volume :=
    memLp_top_of_bound (hc n).aestronglyMeasurable C (Eventually.of_forall (hb n))
  let v (n : ℕ) := (hu n).toLp (u n)
  have hv (n : ℕ) : ‖v n‖ ≤ C := by
    apply Lp.norm_le_of_ae_bound_top ((norm_nonneg _).trans (hb n 0))
    filter_upwards [(hu n).coeFn_toLp] with x hx
    exact hx.symm ▸ hb n x
  let P := (ContinuousLinearMap.mul ℂ ℂ).lpPairing (volume : Measure ℝ) ∞ 1
  let d (n : ℕ) : WeakDual ℂ E := StrongDual.toWeakDual (P (v n))
  have hd (n : ℕ) :
      d n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) (‖P‖ * C) := by
    change dist (P (v n)) 0 ≤ ‖P‖ * C
    rw [dist_zero_right]
    exact (P.le_opNorm (v n)).trans (mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _))
  obtain ⟨f, _, φ, hφ, hl⟩ := WeakDual.isSeqCompact_closedBall ℂ E 0 (‖P‖ * C) hd
  refine ⟨φ, hφ, fun ψ hψ => ⟨f (hψ.toL1 ψ), ?_⟩⟩
  have ht := ((WeakDual.eval_continuous (𝕜 := ℂ) (hψ.toL1 ψ)).tendsto f).comp hl
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  change P (v (φ n)) (hψ.toL1 ψ) = _
  unfold P
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(hu (φ n)).coeFn_toLp, hψ.coeFn_toL1] with x hx hy
  exact congrArg₂ (· * ·) hx hy

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
