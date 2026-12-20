module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Center
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.BochnerBasic
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialCluster
import MaximalCorrelation.Bound

/-! Single-site decay of a centered continuous scalar observable. For
separations at least four the maximal correlation estimate applies with
both radii zero. Cauchy–Schwarz covers all shorter separations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation
  (IsLocalL2 IsReflectionPositiveState covariance_sq_le maximal_correlation_bound_explicit)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem abs_corr_decay (hr : IsReflectionPositiveState ν.toMeasure) (A : C(Spin N,ℝ))
    (hm : (∫ σ, A (σ 0) ∂ν.toMeasure) = 0) (x : Site) :
    |corr ν A x| ≤ 375 / (1 + dist x 0) * corr ν A 0 := by
  let X (y : Site) (σ : SpinConfiguration N) := A (σ y)
  have hX (y : Site) : IsLocalL2 ν.toMeasure (Metric.closedBall y (0 : ℕ)) (X y) := by
    have hc : Continuous (X y) := A.continuous.comp (continuous_apply y)
    refine ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),?_⟩
    exact fun σ τ h => congrArg A (h y (Metric.mem_closedBall_self (by simp)))
  have hvar (y : Site) : variance (X y) ν.toMeasure ≤ corr ν A 0 := by
    refine (variance_le_expectation_sq (hX y).memLp.aestronglyMeasurable).trans_eq ?_
    simpa only [sub_self,X,Pi.pow_apply,sq] using corr_shift hr.stationary A y y
  have h₀ := (variance_nonneg _ _).trans (hvar 0)
  have hs : Real.sqrt (variance (X 0) ν.toMeasure * variance (X x) ν.toMeasure) ≤
      corr ν A 0 :=
    (Real.sqrt_le_sqrt (mul_le_mul (hvar 0) (hvar x) (variance_nonneg _ _) h₀)).trans_eq
      (Real.sqrt_mul_self h₀)
  have he : covariance (X 0) (X x) ν.toMeasure = corr ν A x := by
    rw [covariance_eq_sub (hX 0).memLp (hX x).memLp]
    simp only [X,Pi.mul_apply,hm,zero_mul,sub_zero,corr]
  rw [← he]
  rcases le_total 4 (dist x 0) with hd | hd
  · have h := maximal_correlation_bound_explicit (Spin N) ν.toMeasure hr 0 x 0 0
      (by simpa using hd) _ _ (hX 0) (hX x)
    simp only [Nat.cast_zero,add_zero,mul_one,Real.sqrt_one,dist_comm (0 : Site) x] at h
    refine h.trans (mul_le_mul ?_ hs (Real.sqrt_nonneg _) (by positivity))
    rw [div_le_div_iff₀ (by linarith : 0 < dist x 0) (by positivity)]
    linarith
  · have hc := covariance_sq_le (hX 0).memLp (hX x).memLp
    refine (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hc)).trans (hs.trans ?_)
    apply le_mul_of_one_le_left h₀
    rw [one_le_div (by positivity)]
    linarith

theorem exists_probe_decay (hr : IsReflectionPositiveState ν.toMeasure) (b : SpinSpace N) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Site, |corr ν (probe ν b) x| ≤ C / (1 + dist x 0) := by
  have hm := mass_nonneg ν b
  refine ⟨1 + 375 * mass ν b,by positivity,fun x => ?_⟩
  refine (abs_corr_decay hr (probe ν b) (probe_mean ν b) x).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
