module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Box
import ONModel3D.StatisticalMechanics.Translation
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The mean absolute error of the dyadic box reading in
continuity/marginal.md, lines 45–59. At fixed scale it is continuous
in the law and uniformly Lipschitz in the proposed mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory Filter
open scoped Topology
open Periodic (cube cube_nonempty)

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {Q : Spin N → ℝ} {m : ℝ}

def meanError (Q : Spin N → ℝ) (m : ℝ) (a : ℕ) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    ℝ := ∫ σ, |boxMean a Q σ - m| ∂μ.toMeasure

private theorem meanError_diff_le (hQ : Continuous Q) (m n : ℝ) (a r : ℕ)
    (μ : ProbabilityMeasure (SpinConfiguration N)) :
    |meanError Q m a μ - meanError Q n r μ| ≤
      ∫ σ, |(boxMean a Q σ - m) - (boxMean r Q σ - n)| ∂μ.toMeasure := by
  have hc (a : ℕ) (m : ℝ) : Continuous fun σ => boxMean a Q σ - m :=
    (continuous_boxMean a hQ).sub continuous_const
  have hi (a : ℕ) (m : ℝ) : Integrable (fun σ => |boxMean a Q σ - m|) μ.toMeasure :=
    (hc a m).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [meanError, meanError, ← integral_sub (hi a m) (hi r n)]
  exact abs_integral_le_integral_abs.trans (integral_mono ((hi a m).sub (hi r n)).abs
    (((hc a m).sub (hc r n)).abs.integrable_of_hasCompactSupport (.of_compactSpace _))
    fun _ => abs_abs_sub_abs_le_abs_sub _ _)

theorem abs_meanError_sub_le (hQ : Continuous Q) (m : ℝ) (a r : ℕ)
    (μ : ProbabilityMeasure (SpinConfiguration N)) :
    |meanError Q m a μ - meanError Q m r μ| ≤
      ∫ σ, |boxMean a Q σ - boxMean r Q σ| ∂μ.toMeasure := by
  simpa only [sub_sub_sub_cancel_right] using meanError_diff_le hQ m m a r μ

theorem abs_meanError_sub_mean_le (hQ : Continuous Q) (m n : ℝ) (a : ℕ)
    (μ : ProbabilityMeasure (SpinConfiguration N)) :
    |meanError Q m a μ - meanError Q n a μ| ≤ |m - n| := by
  simpa only [sub_sub_sub_cancel_left, integral_const, probReal_univ, one_smul, abs_sub_comm n m]
    using meanError_diff_le hQ m n a a μ

theorem continuous_meanError (hQ : Continuous Q) (a : ℕ) :
    Continuous (fun p : ℝ × ProbabilityMeasure (SpinConfiguration N) => meanError Q p.1 a p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let G : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => |boxMean a Q σ - p.1|, ((continuous_boxMean a hQ).sub continuous_const).abs⟩
  have hg : Continuous (fun q : ℝ × ProbabilityMeasure (SpinConfiguration N) =>
      meanError Q p.1 a q.2) := (ProbabilityMeasure.continuous_integral_continuousMap G).comp
        continuous_snd
  have ht := (tendsto_iff_dist_tendsto_zero.mp (continuous_fst.tendsto p)).add
    (tendsto_iff_dist_tendsto_zero.mp (hg.tendsto p))
  rw [zero_add] at ht
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ ht)
  intro q
  refine (dist_triangle _ (meanError Q p.1 a q.2) _).trans (add_le_add ?_ le_rfl)
  exact abs_meanError_sub_mean_le hQ _ _ _ _

theorem integral_boxMean (ht : IsTranslationInvariant μ) (hQ : Continuous Q) (a : ℕ) :
    (∫ σ, boxMean a Q σ ∂μ.toMeasure) = ∫ σ, Q (σ 0) ∂μ.toMeasure := by
  have he (x : Site) : (∫ σ, Q (σ x) ∂μ.toMeasure) = ∫ σ, Q (σ 0) ∂μ.toMeasure := by
    have h := integral_translate x μ (F := fun σ => Q (σ 0)) (hQ.comp (continuous_apply 0))
    simpa only [(translationInvariant_iff μ).mp ht x, shift, add_zero] using h.symm
  have hi (x : Site) : Integrable (fun σ => Q (σ x)) μ.toMeasure :=
    (hQ.comp (continuous_apply x)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hn : ((cube a).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (cube_nonempty a).card_pos.ne'
  unfold boxMean
  rw [integral_const_mul, integral_finsetSum _ fun x _ => hi x]
  simp only [he, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

theorem integral_eq_of_meanError_zero (ht : IsTranslationInvariant μ) (hQ : Continuous Q)
    (hz : Tendsto (fun a => meanError Q m a μ) atTop (𝓝 0)) :
    m = ∫ σ, Q (σ 0) ∂μ.toMeasure := by
  refine Eq.symm (sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto hz ?_)))
  refine Eventually.of_forall fun a => ?_
  have hi := (continuous_boxMean a hQ).integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _)
  have he : (∫ _ : SpinConfiguration N, m ∂μ.toMeasure) = m := by simp
  have h := abs_integral_le_integral_abs (μ := μ.toMeasure) (f := fun σ => boxMean a Q σ - m)
  rw [integral_sub hi (integrable_const _), integral_boxMean ht hQ, he] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
