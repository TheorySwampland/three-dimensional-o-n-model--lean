module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.FinitePosterior
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Linarith

/-! The posterior second-moment limit in longitudinal-zero/sparse.md, line 87.
Weak convergence controls the capped squares. Convergence of the full
second moments then gives the common tail cutoff needed for finite records
whose cardinality may vary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory Filter
open scoped Topology

private noncomputable def cappedSquare (n : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t : ℝ => min (t^2) (n : ℝ))
    ((continuous_id.pow 2).min continuous_const) n fun t => by
      rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]
      exact min_le_right _ _

private theorem cappedSquare_limit {ν : ProbabilityMeasure ℝ}
    (hν : Integrable (fun t : ℝ => t^2) ν.toMeasure) :
    Tendsto (fun n => ∫ t, cappedSquare n t ∂ν.toMeasure)
      atTop (𝓝 (∫ t, t^2 ∂ν.toMeasure)) := by
  refine tendsto_integral_of_dominated_convergence (fun t => t^2)
    (fun n => (cappedSquare n).continuous.aestronglyMeasurable) hν
    (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
  · change ‖min (t^2) (n : ℝ)‖ ≤ t^2
    rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]
    exact min_le_left _ _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (t^2))]
      with n hn using (min_eq_left hn).symm

private theorem tail_le_remainder (n : ℕ) (t : ℝ) :
    (if (n : ℝ) + 1 < |t| then t^2 else 0) ≤ 2 * (t^2 - cappedSquare n t) := by
  change _ ≤ 2 * (t^2 - min (t^2) (n : ℝ))
  split
  · rename_i ht
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) + 1) ht.le 2
    rw [sq_abs] at h
    linarith only [h, sq_nonneg (n : ℝ), min_le_right (t^2) (n : ℝ)]
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (min_le_left _ _))

variable {Ω ι : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω) {l : Filter ι}
  {B : ι → Ω → ℝ} {ν : ProbabilityMeasure ℝ}

theorem exists_second_tail (hB : ∀ i, Measurable (B i))
    (hB₂ : ∀ i, Integrable (fun x => B i x ^ 2) μ.toMeasure)
    (hw : Tendsto (fun i => μ.map (B i)) l (𝓝 ν))
    (hν : Integrable (fun t : ℝ => t^2) ν.toMeasure)
    (h₂ : Tendsto (fun i => ∫ x, B i x ^ 2 ∂μ.toMeasure) l (𝓝 (∫ t, t^2 ∂ν.toMeasure)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l,
      (∫ x, if M < |B i x| then B i x ^ 2 else 0 ∂μ.toMeasure) < ε := by
  have ht := (cappedSquare_limit hν).const_sub (∫ t, t^2 ∂ν.toMeasure)
  rw [sub_self] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  have hcap : Tendsto (fun i => ∫ x, cappedSquare n (B i x) ∂μ.toMeasure) l
      (𝓝 (∫ t, cappedSquare n t ∂ν.toMeasure)) := by
    refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw)
      (cappedSquare n)).congr fun i => ?_
    rw [ProbabilityMeasure.toMeasure_map, integral_map (hB i).aemeasurable
      (cappedSquare n).continuous.aestronglyMeasurable]
  refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [(h₂.sub hcap).eventually (gt_mem_nhds hn)] with i hi
  have hi' : Integrable (fun x => cappedSquare n (B i x)) μ.toMeasure :=
    Integrable.of_bound ((cappedSquare n).continuous.measurable.comp (hB i)).aestronglyMeasurable
      ‖cappedSquare n‖ (ae_of_all _ fun x => (cappedSquare n).norm_coe_le_norm (B i x))
  refine lt_of_le_of_lt (integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
    (((hB₂ i).sub hi').const_mul 2) (ae_of_all _ fun x => tail_le_remainder n (B i x))) ?_
  · change 0 ≤ if (n : ℝ) + 1 < |B i x| then B i x ^ 2 else 0
    split
    · exact sq_nonneg _
    · exact le_rfl
  · simp only [Pi.sub_apply, integral_const_mul, integral_sub (hB₂ i) hi']
    linarith only [hi]

theorem tendsto_estimate_sq {I : ι → Type*} [∀ i, Fintype (I i)]
    {p : ∀ i, Ω → I i → ℝ} (hB : ∀ i, Measurable (B i))
    (hB₂ : ∀ i, Integrable (fun x => B i x ^ 2) μ.toMeasure)
    (hw : Tendsto (fun i => μ.map (B i)) l (𝓝 ν))
    (hν : Integrable (fun t : ℝ => t^2) ν.toMeasure)
    (h₂ : Tendsto (fun i => ∫ x, B i x ^ 2 ∂μ.toMeasure) l (𝓝 (∫ t, t^2 ∂ν.toMeasure)))
    (hp : ∀ i k, Measurable (fun x => p i x k)) (hn : ∀ i x k, 0 ≤ p i x k)
    (hs : ∀ i x, ∑ k, p i x k = 1)
    (htest : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ h : I i → ℝ, (∀ k, |h k| ≤ 1) →
      |∫ x, B i x * (∑ k, p i x k * h k) ∂μ.toMeasure| < ε) :
    Tendsto (fun i => ∑ k, mass μ.toMeasure (p i) k *
      estimate μ.toMeasure (p i) (B i) k ^ 2) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨M,hM,hcut⟩ := exists_second_tail μ hB hB₂ hw hν h₂ (ε/4) (by positivity)
  filter_upwards [hcut, htest (ε/4 / M) (by positivity)] with i hi ht
  obtain ⟨g,hg,he⟩ := exists_sum_abs_score μ.toMeasure (hp i) (hn i) (hs i) (hB i) (hB₂ i)
  have hlu : M * (∑ k, |score μ.toMeasure (p i) (B i) k|) < ε/4 := by
    rw [mul_comm, he, ← lt_div_iff₀ hM]
    exact lt_of_le_of_lt (le_abs_self _) (ht g hg)
  have hm (k) : 0 ≤ mass μ.toMeasure (p i) k := integral_nonneg fun x => hn i x k
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (Finset.sum_nonneg fun k _ => mul_nonneg (hm k) (sq_nonneg _))]
  refine (sum_mass_mul_estimate_sq_le_tail μ.toMeasure (hp i) (hn i) (hs i)
    (hB i) (hB₂ i) hM).trans_lt ?_
  linarith only [hlu,hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
