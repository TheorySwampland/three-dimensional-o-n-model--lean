module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Window
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Shell
public import MaximalCorrelation.Covariance
public import MaximalCorrelation.Shift

/-! Covariance of two translated box sums, divided by the fifth
power of the radius. All local tests are allowed. The bound uses
the individual local radii and no separation at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

open ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState covariance_sq_le)

variable {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ]
  {U V : SpinConfiguration N → ℝ} {r s R : ℕ}

def windowSum (R : ℕ) (U : SpinConfiguration N → ℝ) : SpinConfiguration N → ℝ :=
  ∑ x ∈ box R, U ∘ shift x

theorem windowSum_apply (R : ℕ) (U : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) :
    windowSum R U σ = ∑ x ∈ box R, U (shift x σ) := by
  simp only [windowSum,Finset.sum_apply,Function.comp_apply]

def windowCov (μ : Measure (SpinConfiguration N)) (R : ℕ) (U V : SpinConfiguration N → ℝ) : ℝ :=
  covariance (windowSum R U) (windowSum R V) μ / (R : ℝ)^5

def ZeroCross (μ : Measure (SpinConfiguration N)) (U V : SpinConfiguration N → ℝ) : Prop :=
  Tendsto (fun R : ℕ => windowCov μ R U V) atTop (𝓝 0)

omit [IsProbabilityMeasure μ] in
theorem memLp_windowSum (hr : IsReflectionPositiveState μ)
    (hU : IsLocalL2 μ (Metric.closedBall 0 r) U) (R : ℕ) : MemLp (windowSum R U) 2 μ :=
  memLp_finsetSum' _ fun x _ => (hU.shift_ball hr x).memLp

theorem windowCov_eq (hr : IsReflectionPositiveState μ)
    (hU : IsLocalL2 μ (Metric.closedBall 0 r) U) (hV : IsLocalL2 μ (Metric.closedBall 0 s) V)
    (R : ℕ) : windowCov μ R U V =
      (∑ x ∈ box R, ∑ y ∈ box R, covariance (U ∘ shift x) (V ∘ shift y) μ) / (R : ℝ)^5 := by
  unfold windowCov windowSum
  rw [covariance_sum_sum' (X := fun x => U ∘ shift x) (Y := fun y => V ∘ shift y)
    (fun x _ => (hU.shift_ball hr x).memLp) (fun y _ => (hV.shift_ball hr y).memLp)]

omit [IsProbabilityMeasure μ] in
theorem windowCov_self (hr : IsReflectionPositiveState μ)
    (hU : IsLocalL2 μ (Metric.closedBall 0 r) U) (R : ℕ) :
    windowCov μ R U U = variance (windowSum R U) μ / (R : ℝ)^5 := by
  rw [windowCov,covariance_self (memLp_windowSum hr hU R).aemeasurable]

theorem windowCov_sq_le (hr : IsReflectionPositiveState μ)
    (hU : IsLocalL2 μ (Metric.closedBall 0 r) U) (hV : IsLocalL2 μ (Metric.closedBall 0 s) V)
    (R : ℕ) : (windowCov μ R U V)^2 ≤ windowCov μ R U U * windowCov μ R V V := by
  rw [windowCov_self hr hU,windowCov_self hr hV,windowCov,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right
    (covariance_sq_le (memLp_windowSum hr hU R) (memLp_windowSum hr hV R)) (sq_nonneg _)

theorem exists_windowCov_self_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ],
      IsReflectionPositiveState μ → ∀ {r : ℕ} {U : SpinConfiguration N → ℝ},
      IsLocalL2 μ (Metric.closedBall 0 r) U → ∀ R : ℕ, 1 ≤ R →
      windowCov μ R U U ≤ C * (1 + (r : ℝ)) * variance U μ := by
  obtain ⟨C,hC,H⟩ := exists_box_decay_bound
  refine ⟨375 * C,by positivity,?_⟩
  intro N μ _ hr r U hU R hR
  have hp : 0 < (R : ℝ) := by exact_mod_cast hR
  have hv := variance_nonneg U μ
  rw [windowCov_eq hr hU hU,div_le_iff₀ (by positivity)]
  calc
    _ ≤ 375 * (1 + (r : ℝ)) * variance U μ *
        (∑ x ∈ box R, ∑ y ∈ box R, 1 / (1 + dist x y)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      exact (le_abs_self _).trans ((abs_shift_covariance_le hr hU x y).trans_eq (by ring))
    _ ≤ 375 * (1 + (r : ℝ)) * variance U μ * (C * (R : ℝ)^5) :=
      mul_le_mul_of_nonneg_left (H R hR) (by positivity)
    _ = _ := by ring

theorem exists_windowCov_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ],
      IsReflectionPositiveState μ → ∀ {r s : ℕ} {U V : SpinConfiguration N → ℝ},
      IsLocalL2 μ (Metric.closedBall 0 r) U → IsLocalL2 μ (Metric.closedBall 0 s) V →
      ∀ R : ℕ, 1 ≤ R → |windowCov μ R U V| ≤
        C * Real.sqrt ((1 + (r : ℝ)) * (1 + (s : ℝ))) *
          Real.sqrt (variance U μ) * Real.sqrt (variance V μ) := by
  obtain ⟨C,hC,H⟩ := exists_windowCov_self_bound
  refine ⟨C,hC,?_⟩
  intro N μ _ hr r s U V hU hV R hR
  have hv : 0 ≤ windowCov μ R V V := by
    rw [windowCov_self hr hV]
    exact div_nonneg (variance_nonneg _ _) (by positivity)
  have hu := variance_nonneg U μ
  have h := (windowCov_sq_le hr hU hV R).trans
    (mul_le_mul (H hr hU R hR) (H hr hV R hR) hv (by positivity))
  refine (Real.sqrt_sq_eq_abs _).symm.trans_le ((Real.sqrt_le_sqrt h).trans_eq ?_)
  rw [show C * (1 + (r : ℝ)) * variance U μ * (C * (1 + (s : ℝ)) * variance V μ) =
    C^2 * ((1 + (r : ℝ)) * (1 + (s : ℝ))) * variance U μ * variance V μ by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hC.le]

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
