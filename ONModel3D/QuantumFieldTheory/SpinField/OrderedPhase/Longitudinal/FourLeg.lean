module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Block
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.CorrelationDecay

/-! A four-leg comparison turns the one-site correlation bound into
inverse-square decay. Its normalized box variance is then bounded by
a constant times the inverse radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter MeasureTheory ProbabilityTheory
open StatisticalMechanics (shift integral_translate translationInvariant_iff)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState)
open Spectral (corr corr_shift abs_corr_decay)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

private theorem zeroCross_of_sq_decay (hr : IsReflectionPositiveState ν.toMeasure)
    {r : ℕ} {U : SpinConfiguration N → ℝ}
    (hU : IsLocalL2 ν.toMeasure (Metric.closedBall 0 r) U)
    {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ x y : Site, covariance (U ∘ shift x) (U ∘ shift y) ν.toMeasure ≤
      B * (1 / (1 + dist x y)^2)) : ZeroCross ν.toMeasure U U := by
  obtain ⟨C,_,hC⟩ := exists_box_decay_sq_bound
  have ht : Tendsto (fun R : ℕ => B * C / (R : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (.of_forall fun R => ?_) ?_ ht
  · rw [windowCov_self hr hU]
    exact div_nonneg (variance_nonneg _ _) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with R hR
    have hp : 0 < (R : ℝ) := by exact_mod_cast hR
    rw [windowCov_eq hr hU hU,div_le_iff₀ (by positivity)]
    calc
      _ ≤ B * (∑ x ∈ box R, ∑ y ∈ box R, 1 / (1 + dist x y)^2) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hd x y
      _ ≤ B * (C * (R : ℝ)^4) := mul_le_mul_of_nonneg_left (hC R hR) hB
      _ = _ := by field_simp

theorem zeroCross_of_fourLeg (hr : IsReflectionPositiveState ν.toMeasure)
    (U Y : C(Spin N,ℝ)) (hU : (∫ σ, U (σ 0) ∂ν.toMeasure) = 0)
    (hY : (∫ σ, Y (σ 0) ∂ν.toMeasure) = 0)
    (hfour : ∀ x : Site, |corr ν U x| ≤ (corr ν Y x)^2) :
    ZeroCross ν.toMeasure (fun σ => U (σ 0)) (fun σ => U (σ 0)) := by
  let F (σ : SpinConfiguration N) := U (σ 0)
  have hc : Continuous F := U.continuous.comp (continuous_apply 0)
  have hf : IsLocalL2 ν.toMeasure (Metric.closedBall 0 (0 : ℕ)) F := by
    refine ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),?_⟩
    exact fun σ τ h => congrArg U (h 0 (Metric.mem_closedBall_self (by simp)))
  have hm (x : Site) : (∫ σ, U (σ x) ∂ν.toMeasure) = 0 := by
    have h := integral_translate x ν hc
    rw [(translationInvariant_iff _).mp hr.stationary x] at h
    simpa only [F,shift,add_zero] using h.symm.trans hU
  refine zeroCross_of_sq_decay hr hf (sq_nonneg (375 * corr ν Y 0)) fun x y => ?_
  have hi (z : Site) : MemLp (F ∘ shift z) 2 ν.toMeasure := (hf.shift_ball hr z).memLp
  have he : covariance (F ∘ shift x) (F ∘ shift y) ν.toMeasure = corr ν U (y-x) := by
    rw [covariance_eq_sub (hi x) (hi y)]
    simp only [F,Function.comp_apply,shift,add_zero,Pi.mul_apply,hm,zero_mul,sub_zero,
      corr_shift hr.stationary]
  rw [he]
  refine (le_abs_self _).trans ((hfour (y-x)).trans ?_)
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_corr_decay hr Y hY (y-x)) 2
  rw [sq_abs,dist_zero_right,← dist_eq_norm,dist_comm y x] at h
  exact h.trans_eq (by rw [div_mul_eq_mul_div,div_pow,one_div,← div_eq_mul_inv])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
