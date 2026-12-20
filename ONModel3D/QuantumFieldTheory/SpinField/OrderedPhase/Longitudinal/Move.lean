module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Block

/-! The normalized box covariance is asymptotically unchanged by a fixed
translation or finite box average of its bounded first observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
open QFTModel.ONModel3D.StatisticalMechanics (shift)
open QFTInfra.LatticeMaximalCorrelation
  (IsLocalL2 IsReflectionPositiveState covariance_sq_le shift_shift)

variable {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ]
  {U V W : SpinConfiguration N → ℝ} {r s R : ℕ}

omit [IsProbabilityMeasure μ] in
theorem memLp_windowSum_shift (hr : IsReflectionPositiveState μ)
    (hU : IsLocalL2 μ (Metric.closedBall 0 r) U) (R : ℕ) (u : Site) :
    MemLp (windowSum R (U ∘ shift u)) 2 μ :=
  memLp_finsetSum' _ fun x _ => ((hU.shift_ball hr u).shift_ball hr x).memLp

private theorem scaled_variance_le {X : SpinConfiguration N → ℝ} (hX : MemLp X 2 μ)
    {e : ℝ} (h : ∀ σ, |(R : ℝ) ^ (-(5 : ℝ) / 2) * X σ| ≤ e) :
    variance X μ / (R : ℝ) ^ 5 ≤ e ^ 2 := by
  have he : ((R : ℝ) ^ (-(5 : ℝ) / 2)) ^ 2 = ((R : ℝ) ^ 5)⁻¹ := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg R),
      show -(5 : ℝ) / 2 * ((2 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (Nat.cast_nonneg R), Real.rpow_natCast]
  rw [div_eq_inv_mul, ← he, ← variance_smul]
  have hm := hX.const_smul ((R : ℝ) ^ (-(5 : ℝ) / 2))
  refine (variance_le_expectation_sq hm.aestronglyMeasurable).trans ?_
  refine (integral_mono hm.integrable_sq (integrable_const (e ^ 2)) ?_).trans_eq (by simp)
  intro σ
  change ((R : ℝ) ^ (-(5 : ℝ) / 2) * X σ) ^ 2 ≤ e ^ 2
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h σ) 2

private theorem windowCov_sub_sq_le (hr : IsReflectionPositiveState μ)
    (hU : IsLocalL2 μ (Metric.closedBall 0 r) U) (hV : IsLocalL2 μ (Metric.closedBall 0 s) V)
    (hW : MemLp (windowSum R W) 2 μ) {e : ℝ}
    (h : ∀ σ, |(R : ℝ) ^ (-(5 : ℝ) / 2) * (windowSum R W σ - windowSum R U σ)| ≤ e) :
    (windowCov μ R W V - windowCov μ R U V) ^ 2 ≤ e ^ 2 * windowCov μ R V V := by
  have hu := memLp_windowSum hr hU R
  have hv := memLp_windowSum hr hV R
  rw [windowCov_self hr hV, windowCov, windowCov, ← sub_div, ← covariance_sub_left hW hu hv,
    div_pow]
  refine (div_le_div_of_nonneg_right (covariance_sq_le (hW.sub hu) hv) (sq_nonneg _)).trans ?_
  rw [sq ((R : ℝ) ^ 5), ← div_mul_div_comm]
  exact mul_le_mul_of_nonneg_right (scaled_variance_le (hW.sub hu) h)
    (div_nonneg (variance_nonneg _ _) (by positivity))

theorem tendsto_windowCov_shift_sub (hr : IsReflectionPositiveState μ)
    (hU : IsLocalL2 μ (Metric.closedBall 0 r) U) (hV : IsLocalL2 μ (Metric.closedBall 0 s) V)
    (hb : ∀ σ, |U σ| ≤ 1) (u : Site) :
    Tendsto (fun R : ℕ => windowCov μ R (U ∘ shift u) V - windowCov μ R U V) atTop (𝓝 0) := by
  obtain ⟨C, _, hc⟩ := exists_windowCov_self_bound
  obtain ⟨e, he, he'⟩ := exists_scaled_box_shift_control {u}
  have ht := ((he.pow 2).mul_const (C * (1 + (s : ℝ)) * variance V μ)).sqrt
  rw [zero_pow (by decide : 2 ≠ 0), zero_mul, Real.sqrt_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [he', eventually_ge_atTop 1] with R heR hR
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  refine (windowCov_sub_sq_le hr hU hV (memLp_windowSum_shift hr hU R u) (e := e R) ?_).trans
    (mul_le_mul_of_nonneg_left (hc hr hV R hR) (sq_nonneg _))
  intro σ
  have hs (x : Site) : (U ∘ shift u) (shift x σ) = U (shift (x + u) σ) :=
    congrFun (shift_shift x u U) σ
  simp only [windowSum_apply, hs]
  exact heR u (Finset.mem_singleton_self _) (fun x => U (shift x σ)) (fun _ => hb _)

theorem windowCov_average (hr : IsReflectionPositiveState μ)
    (hU : IsLocalL2 μ (Metric.closedBall 0 r) U) (hV : IsLocalL2 μ (Metric.closedBall 0 s) V)
    (b R : ℕ) :
    windowCov μ R (((box b).card : ℝ)⁻¹ • windowSum b U) V =
      ((box b).card : ℝ)⁻¹ * ∑ u ∈ box b, windowCov μ R (U ∘ shift u) V := by
  have hs : windowSum R (((box b).card : ℝ)⁻¹ • windowSum b U) =
      ((box b).card : ℝ)⁻¹ • ∑ u ∈ box b, windowSum R (U ∘ shift u) := by
    funext σ
    simp only [windowSum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Function.comp_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  unfold windowCov
  rw [hs, covariance_smul_left, covariance_sum_left' (X := fun u => windowSum R (U ∘ shift u))
    (fun u _ => memLp_windowSum_shift hr hU R u) (memLp_windowSum hr hV R),
    mul_div_assoc, Finset.sum_div]

theorem tendsto_windowCov_average_sub (hr : IsReflectionPositiveState μ)
    (hU : IsLocalL2 μ (Metric.closedBall 0 r) U) (hV : IsLocalL2 μ (Metric.closedBall 0 s) V)
    (hb : ∀ σ, |U σ| ≤ 1) (b : ℕ) :
    Tendsto (fun R : ℕ => windowCov μ R (((box b).card : ℝ)⁻¹ • windowSum b U) V -
      windowCov μ R U V) atTop (𝓝 0) := by
  have ht := (tendsto_finsetSum (box b) fun u _ =>
    tendsto_windowCov_shift_sub hr hU hV hb u).const_mul ((box b).card : ℝ)⁻¹
  rw [Finset.sum_const_zero, mul_zero] at ht
  have hc : ((box b).card : ℝ) ≠ 0 := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    positivity
  refine ht.congr' (Eventually.of_forall fun R => ?_)
  dsimp only
  rw [windowCov_average hr hU hV, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
