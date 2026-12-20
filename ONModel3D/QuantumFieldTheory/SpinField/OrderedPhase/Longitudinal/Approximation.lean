module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Linear
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Approximation of a local observable in a fixed lattice window.
The covariance estimate is uniform in the size of the translated box,
so the approximation can be chosen before the box tends to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState)

variable {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ]
  {U V : SpinConfiguration N → ℝ} {U' : ℕ → SpinConfiguration N → ℝ} {r s : ℕ}

theorem ZeroCross.of_self (h : ZeroCross μ U U) (hr : IsReflectionPositiveState μ)
    (hU : IsLocalL2 μ (Metric.closedBall 0 r) U) (hV : IsLocalL2 μ (Metric.closedBall 0 s) V) :
    ZeroCross μ U V := by
  obtain ⟨C,_,H⟩ := exists_windowCov_self_bound
  unfold ZeroCross at h ⊢
  have ht := (h.mul_const (C * (1 + (s : ℝ)) * variance V μ)).sqrt
  rw [zero_mul,Real.sqrt_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop 1] with R hR
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have h0 : 0 ≤ windowCov μ R U U := by
    rw [windowCov_self hr hU]
    exact div_nonneg (variance_nonneg _ _) (by positivity)
  exact (windowCov_sq_le hr hU hV R).trans (mul_le_mul_of_nonneg_left (H hr hV R hR) h0)

theorem ZeroCross.of_l2_approximation (hr : IsReflectionPositiveState μ)
    (hU : IsLocalL2 μ (Metric.closedBall 0 r) U) (hV : IsLocalL2 μ (Metric.closedBall 0 s) V)
    (hUn : ∀ n, IsLocalL2 μ (Metric.closedBall 0 r) (U' n))
    (hz : ∀ n, ZeroCross μ (U' n) V)
    (hlim : Tendsto (fun n => ∫ σ, (U' n σ - U σ)^2 ∂μ) atTop (𝓝 0)) :
    ZeroCross μ U V := by
  obtain ⟨C,_,H⟩ := exists_windowCov_bound
  have hv : Tendsto (fun n => variance (U' n - U) μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ => variance_nonneg _ _)
      (fun n => variance_le_expectation_sq ((hUn n).sub hU).memLp.aestronglyMeasurable) hlim
  have hb := (hv.sqrt.const_mul (C * Real.sqrt ((1 + (r : ℝ)) * (1 + (s : ℝ))))).mul_const
    (Real.sqrt (variance V μ))
  rw [Real.sqrt_zero,mul_zero,zero_mul] at hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (hb.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [eventually_ge_atTop 1,Metric.tendsto_nhds.mp (hz n) (ε/2) (half_pos hε)]
    with R hR hsmall
  have hdiff : dist (windowCov μ R U V) (windowCov μ R (U' n) V) < ε/2 := by
    rw [dist_comm,Real.dist_eq,← windowCov_sub_left hr (hUn n).memLp hU.memLp hV.memLp]
    exact (H hr ((hUn n).sub hU) hV R hR).trans_lt hn
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hdiff hsmall).trans_eq (add_halves ε))

theorem ZeroCross.of_bounded_ae (hr : IsReflectionPositiveState μ)
    (hU : IsLocalL2 μ (Metric.closedBall 0 r) U) (hV : IsLocalL2 μ (Metric.closedBall 0 s) V)
    (hUn : ∀ n, IsLocalL2 μ (Metric.closedBall 0 r) (U' n))
    (hz : ∀ n, ZeroCross μ (U' n) V)
    (B : ℝ) (hb : ∀ n, ∀ᵐ σ ∂μ, |U' n σ| ≤ B)
    (ht : ∀ᵐ σ ∂μ, Tendsto (fun n => U' n σ) atTop (𝓝 (U σ))) :
    ZeroCross μ U V := by
  apply ZeroCross.of_l2_approximation hr hU hV hUn hz
  have hB : ∀ᵐ σ ∂μ, |U σ| ≤ B := by
    filter_upwards [ae_all_iff.mpr hb,ht] with σ hσ htσ
    exact le_of_tendsto htσ.abs (Eventually.of_forall hσ)
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n σ => (U' n σ - U σ)^2) (f := fun _ => (0 : ℝ)) (fun _ => (B+B)^2)
    (fun n => (((hUn n).measurable.sub hU.measurable).pow_const 2).aestronglyMeasurable)
    (integrable_const _) (fun n => ?_) ?_
  · simpa only [integral_zero] using h
  · filter_upwards [hb n,hB] with σ hσ hσ'
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hσ hσ')) 2
  · filter_upwards [ht] with σ hσ
    simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using (hσ.sub_const (U σ)).pow 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
