module

public import ONModel3D.StatisticalMechanics.Cylinder.Cone.Disk
public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic

/-! The first four coefficients of a normalized logarithm are obtained
from the identity between the derivative and the logarithmic derivative.
Only the terms needed for a centered real reading are used. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone

open MeasureTheory ProbabilityTheory Metric Filter

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {L : ℂ → ℂ} {R K : ℝ}

private theorem interior_all (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Continuous X) :
    interior (integrableExpSet X μ) = Set.univ := by
  have h : integrableExpSet X μ = Set.univ := Set.eq_univ_of_forall fun x =>
    ((hX.const_mul x).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [h, interior_univ]

theorem geometry (hR : 0 < R) (hK : 0 < K) (hX : Continuous X)
    (hn : ∀ z ∈ ball (0:ℂ) R, complexMGF X μ z ≠ 0)
    (hb : ∀ z ∈ ball (0:ℂ) R, ∀ ω, z.re * X ω ≤ K) :
    Disk (complexMGF X μ) R K := by
  refine ⟨hR, hK, fun z => (analyticAt_complexMGF (by rw [interior_all μ hX]; trivial)).differentiableAt,
    by simp [complexMGF], hn, ?_⟩
  intro z hz
  refine norm_complexMGF_le_mgf.trans ?_
  have hi : Integrable (fun ω => Real.exp (z.re * X ω)) μ :=
    (hX.const_mul z.re).rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [mgf]
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hi (integrable_const (Real.exp K)) (fun ω => Real.exp_le_exp.mpr (hb z hz ω))

theorem coefficient (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Continuous X) (j : ℕ) :
    iteratedDeriv j (complexMGF X μ) 0 = ((∫ ω, X ω ^ j ∂μ : ℝ) : ℂ) := by
  rw [iteratedDeriv_complexMGF (by rw [interior_all μ hX]; trivial)]
  simp only [zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow]
  exact integral_ofReal

theorem Branch.first (h : Branch (complexMGF X μ) L R K)
    (hX : Continuous X) (hm : (∫ ω, X ω ∂μ) = 0) :
    iteratedDeriv 1 L 0 = 0 := by
  have he := h.recurrence 0
  simpa only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one,
    one_mul, Nat.sub_zero, iteratedDeriv_zero, h.origin, mul_one, coefficient μ hX 1,
    pow_one, hm, Complex.ofReal_zero] using he.symm

theorem Branch.second (h : Branch (complexMGF X μ) L R K)
    (hX : Continuous X) (hm : (∫ ω, X ω ∂μ) = 0) :
    iteratedDeriv 2 L 0 = ((∫ ω, X ω ^ 2 ∂μ : ℝ) : ℂ) := by
  have he := h.recurrence 1
  rw [coefficient μ hX 2] at he
  simpa [Finset.sum_range_succ, h.first hX hm, h.origin] using he.symm

theorem Branch.fourth (h : Branch (complexMGF X μ) L R K)
    (hX : Continuous X) (hm : (∫ ω, X ω ∂μ) = 0) :
    iteratedDeriv 4 L 0 =
      (((∫ ω, X ω ^ 4 ∂μ) - 3 * (∫ ω, X ω ^ 2 ∂μ)^2 : ℝ) : ℂ) := by
  have he := h.recurrence 3
  have h₁ := h.first hX hm
  have h₂ := h.second hX hm
  have hf : iteratedDeriv 1 (complexMGF X μ) 0 = 0 := by
    rw [coefficient μ hX 1]
    simp only [pow_one, hm, Complex.ofReal_zero]
  rw [coefficient μ hX 4] at he
  norm_num [Finset.sum_range_succ, Nat.choose, h₁, h₂, hf, h.origin, coefficient μ hX 2] at he
  push_cast
  linear_combination -he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone
