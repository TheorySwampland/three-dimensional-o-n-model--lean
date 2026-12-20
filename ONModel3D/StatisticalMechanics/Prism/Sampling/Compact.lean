module

public import ONModel3D.StatisticalMechanics.Prism.OddSeries
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Decay
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Wave
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-! Compactly supported densities in prism/sampling.md, lines 95–99.
The half-integer moments are the coefficients of the sine transform,
with an exponential bound set by the support radius. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter MeasureTheory Real
open scoped Topology

variable {w : ℝ → ℂ} {ε : ℝ}

private theorem exp_halfIndex (k : ℕ) (ε : ℝ) :
    exp (halfIndex k * ε) = exp (ε/2) ^ (2*k+1) := by
  rw [← exp_natCast_mul, halfIndex]
  congr 1
  ring

theorem norm_compact_moment_le (hc : Continuous w) (hs : HasCompactSupport w)
    (hb : tsupport w ⊆ Set.Icc (-ε) ε) (k : ℕ) :
    ‖laplace w (halfIndex k)‖ ≤ (∫ t, ‖w t‖) * exp (ε/2) ^ (2*k+1) := by
  rw [← exp_halfIndex]
  exact norm_laplace_le_mass hc hs _ _ fun t ht =>
    mul_le_mul_of_nonneg_left (hb ht).2 (halfIndex_pos k).le

private theorem compact_exponential_bound (hc : Continuous w) (hs : HasCompactSupport w)
    (hb : tsupport w ⊆ Set.Icc (-ε) ε) (k : ℕ) :
    Integrable (fun t => exp (halfIndex k * |t|) * ‖w t‖) ∧
    (∫ t, exp (halfIndex k * |t|) * ‖w t‖) ≤ (∫ t, ‖w t‖) * exp (ε/2) ^ (2*k+1) := by
  have hu (t : ℝ) :
      exp (halfIndex k * |t|) * ‖w t‖ ≤ ‖w t‖ * exp (ε/2) ^ (2*k+1) := by
    by_cases ht : t ∈ tsupport w
    · rw [mul_comm, ← exp_halfIndex]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (abs_le.mpr (hb ht)) (halfIndex_pos k).le)) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero, mul_zero, zero_mul]
  have hw : Integrable w := hc.integrable_of_hasCompactSupport hs
  have hi := hw.norm.mul_const (exp (ε/2) ^ (2*k+1))
  have hj : Integrable (fun t => exp (halfIndex k * |t|) * ‖w t‖) := by
    refine hi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (norm_nonneg _))]
    exact hu t
  exact ⟨hj, (integral_mono hj hi hu).trans_eq (integral_mul_const _ _)⟩

theorem wave_eq_oddSeries (hc : Continuous w) (hs : HasCompactSupport w)
    (hb : tsupport w ⊆ Set.Icc (-ε) ε) (x : ℝ) :
    wave w x = oddSeries (fun k => laplace w (halfIndex k)) x := by
  let M := ∫ t, ‖w t‖
  let R := exp (ε/2)
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hR : 0 ≤ R := (exp_pos _).le
  have ht : Tendsto (partialWave w x) atTop
      (𝓝 (oddSeries (fun k => laplace w (halfIndex k)) x)) :=
    (summable_oddSeries hM hR (norm_compact_moment_le hc hs hb) x).hasSum.tendsto_sum_nat
  have hz : Tendsto (fun n => wave w x - partialWave w x n) atTop (𝓝 0) := by
    have hsum : Summable (fun n : ℕ => M * ((R*|x|)^(2*n+1) / ((2*n+1).factorial : ℝ))) :=
      ((Real.summable_pow_div_factorial (R*|x|)).mul_left M).comp_injective
        (show Function.Injective (fun n : ℕ => 2*n+1) from by intro a b h; dsimp at h; omega)
    refine squeeze_zero_norm (fun n => ?_) hsum.tendsto_atTop_zero
    obtain ⟨hi, he⟩ := compact_exponential_bound hc hs hb n
    refine (wave_error hc (hc.integrable_of_hasCompactSupport hs) hi x).trans
      ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_)
    unfold M R
    rw [mul_pow]
    ring
  have hl := hz.add ht
  simp only [sub_add_cancel, zero_add] at hl
  exact tendsto_nhds_unique tendsto_const_nhds hl

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
