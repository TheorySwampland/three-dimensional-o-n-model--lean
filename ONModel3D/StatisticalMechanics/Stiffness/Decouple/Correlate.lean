module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.CorrelationDecay
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.MaximalLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import MaximalCorrelation.Bound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Functions of single spins in a homogeneous phase are nearly orthogonal on
average. The correlation of two centered functions at distance d is at most a
multiple of 1 / (1 + d) times their norms, so the square of the norm of a sum over
a box of radius r is at most a multiple of r ^ 2 times the sum of the squares. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation
  (IsLocalL2 covariance_sq_le maximal_correlation_bound_explicit)
open QuantumFieldTheory.SpinField.Critical (contactWeight contactWeight_nonneg contactWeight_row)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The mean square of a function of one spin. -/
def level (ν : ProbabilityMeasure (SpinConfiguration N)) (A : C(Spin N, ℝ)) (x : Site) : ℝ :=
  ∫ σ, A (σ x) ^ 2 ∂ν.toMeasure

theorem level_nonneg (ν : ProbabilityMeasure (SpinConfiguration N)) (A : C(Spin N, ℝ)) (x : Site) :
    0 ≤ level ν A x := integral_nonneg fun _ => sq_nonneg _

/-- Decay of the covariance of two functions of single spins. -/
theorem abs_site_covariance_le (hβ : 0 < β) (hν : IsPhase β ν) (A B : C(Spin N, ℝ)) (x y : Site) :
    |covariance (fun σ => A (σ x)) (fun σ => B (σ y)) ν.toMeasure| ≤
      375 * contactWeight (x - y) * Real.sqrt (level ν A x * level ν B y) := by
  have hr := QuantumFieldTheory.SpinField.OrderedPhase.reflectionPositive_of_maximal hβ
    hν.stationary hν.gibbs hν.length
  have hX (A : C(Spin N, ℝ)) (y : Site) :
      IsLocalL2 ν.toMeasure (Metric.closedBall y (0 : ℕ)) fun σ : SpinConfiguration N => A (σ y) := by
    have hc : Continuous fun σ : SpinConfiguration N => A (σ y) :=
      A.continuous.comp (continuous_apply y)
    refine ⟨hc.measurable, hc.memLp_of_hasCompactSupport (.of_compactSpace _), ?_⟩
    exact fun σ τ h => congrArg A (h y (Metric.mem_closedBall_self (by simp)))
  have hvar (A : C(Spin N, ℝ)) (y : Site) :
      variance (fun σ => A (σ y)) ν.toMeasure ≤ level ν A y :=
    variance_le_expectation_sq (hX A y).memLp.aestronglyMeasurable
  have hs : Real.sqrt (variance (fun σ => A (σ x)) ν.toMeasure *
      variance (fun σ => B (σ y)) ν.toMeasure) ≤ Real.sqrt (level ν A x * level ν B y) :=
    Real.sqrt_le_sqrt (mul_le_mul (hvar A x) (hvar B y) (variance_nonneg _ _) (level_nonneg ν A x))
  have hw : contactWeight (x - y) = (1 + dist x y)⁻¹ := by rw [contactWeight, dist_eq_norm]
  rw [hw]
  rcases le_total 4 (dist x y) with hd | hd
  · have h := maximal_correlation_bound_explicit (Spin N) ν.toMeasure hr x y 0 0
      (by simpa using hd) _ _ (hX A x) (hX B y)
    simp only [Nat.cast_zero, add_zero, mul_one, Real.sqrt_one] at h
    refine h.trans (mul_le_mul ?_ hs (Real.sqrt_nonneg _) (by positivity))
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith : 0 < dist x y) (by positivity)]
    linarith
  · have hc := covariance_sq_le (hX A x).memLp (hX B y).memLp
    refine (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hc)).trans (hs.trans ?_)
    apply le_mul_of_one_le_left (Real.sqrt_nonneg _)
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
