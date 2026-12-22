module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The last step of `non-gaussianity/returnmark/step.md`, (3) to (2).
The mass is not divided by the response of the cell. This also applies
to an arrival history of zero response, before averaging over histories. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {Z : Ω → ℝ} {S : Set Ω} {c C l : ℝ}

/-- The response, second moment and surviving marked mass use one trial law.
`S` can depend on both the bridge (including its endpoint) and the new wave. -/
structure Estimate (μ : Measure Ω) (Z : Ω → ℝ) (S : Set Ω) (c C : ℝ) : Prop where
  measurable : MeasurableSet S
  first_integrable : Integrable Z μ
  second_integrable : Integrable (fun x => Z x ^ 2) μ
  first : c * μ.real univ ≤ ∫ x, Z x ∂μ
  second : (∫ x, Z x ^ 2 ∂μ) ≤ C * μ.real univ
  screened : (∫ x in S, Z x ∂μ) ≤ c / 2 * μ.real univ

/-- Weight retained on success, with a reserve `l` on failure. -/
def keep (l : ℝ) (S : Set Ω) (x : Ω) : ℝ :=
  l + (1 - l) * S.indicator 1 x

omit [MeasurableSpace Ω] in
theorem keep_bounds (hl' : l ≤ 1) (S : Set Ω) (x : Ω) :
    l ≤ keep l S x ∧ keep l S x ≤ 1 := by
  by_cases hx : x ∈ S
  · simp [keep, hx, hl']
  · simp [keep, hx, hl']

theorem integrable_keep (l : ℝ) (hS : MeasurableSet S) : Integrable (keep l S) μ :=
  (integrable_const l).add (((integrable_const (1 : ℝ)).indicator hS).const_mul _)

theorem integral_keep (l : ℝ) (hS : MeasurableSet S) :
    (∫ x, keep l S x ∂μ) = μ.real univ - (1 - l) * μ.real Sᶜ := by
  unfold keep
  have hi : Integrable (fun x => (1 - l) * S.indicator 1 x) μ :=
    ((integrable_const (1 : ℝ)).indicator hS).const_mul _
  rw [integral_add (integrable_const _) hi,
    integral_const, smul_eq_mul, integral_const_mul, integral_indicator_one hS, measureReal_compl hS]
  ring

/-- Integrate the square `(c Z - 2 C)²` on the rejected part. This is the
Cauchy–Schwarz bound in the units of the original (possibly zero) mass. -/
theorem Estimate.rejected (h : Estimate μ Z S c C) (hc : 0 < c) (hC : 0 < C) :
    c ^ 2 / (4 * C) * μ.real univ ≤ μ.real Sᶜ := by
  have h₁ : c / 2 * μ.real univ ≤ ∫ x in Sᶜ, Z x ∂μ := by
    linarith only [h.first, h.screened, integral_add_compl h.measurable h.first_integrable]
  have h₂ : (∫ x in Sᶜ, Z x ^ 2 ∂μ) ≤ C * μ.real univ :=
    (setIntegral_le_integral h.second_integrable (ae_of_all _ fun x => sq_nonneg (Z x))).trans
      h.second
  have h₃ : 0 ≤ ∫ x in Sᶜ, (c ^ 2 * Z x ^ 2 - (4 * c * C) * Z x + 4 * C ^ 2) ∂μ := by
    apply integral_nonneg
    intro x
    change 0 ≤ c ^ 2 * Z x ^ 2 - (4 * c * C) * Z x + 4 * C ^ 2
    nlinarith only [sq_nonneg (c * Z x - 2 * C)]
  have hi : Integrable (fun x => c ^ 2 * Z x ^ 2) (μ.restrict Sᶜ) :=
    h.second_integrable.integrableOn.const_mul _
  have hj : Integrable (fun x => (4 * c * C) * Z x) (μ.restrict Sᶜ) :=
    h.first_integrable.integrableOn.const_mul _
  have hk : Integrable (fun x => c ^ 2 * Z x ^ 2 - (4 * c * C) * Z x) (μ.restrict Sᶜ) :=
    hi.sub hj
  rw [integral_add hk (integrable_const _), integral_sub hi hj,
    integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul] at h₃
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hC
  linarith only [h₃, mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4 * c * C by positivity),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg c)]

theorem Estimate.success (h : Estimate μ Z S c C) (hc : 0 < c) (hC : 0 < C) :
    μ.real S ≤ (1 - c ^ 2 / (4 * C)) * μ.real univ := by
  have he := h.rejected hc hC
  rw [measureReal_compl h.measurable] at he
  linarith only [he]

theorem Estimate.retained (h : Estimate μ Z S c C) (hc : 0 < c) (hC : 0 < C)
    (hl : l ≤ 1 / 2) :
    (∫ x, keep l S x ∂μ) ≤ (1 - c ^ 2 / (4 * C) / 2) * μ.real univ := by
  rw [integral_keep l h.measurable]
  have h₁ := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - l by linarith only [hl])
    (measureReal_nonneg (μ := μ) (s := Sᶜ))
  linarith only [h₁, h.rejected hc hC]

/-- The exponent depends only on the two relative moment constants. -/
def cost (c C : ℝ) := -Real.logb 2 (1 - c ^ 2 / (4 * C) / 2)

theorem cost_spec (hc : 0 < c) (hC : 0 < C) (hη : c ^ 2 / (4 * C) ≤ 1) :
    0 < cost c C ∧ (2 : ℝ) ^ (-cost c C) = 1 - c ^ 2 / (4 * C) / 2 := by
  have hp : 0 < 1 - c ^ 2 / (4 * C) / 2 := by linarith only [hη]
  have ht : 1 - c ^ 2 / (4 * C) / 2 < 1 := sub_lt_self _ (by positivity)
  unfold cost
  rw [neg_neg]
  exact ⟨neg_pos.mpr (Real.logb_neg (by norm_num) hp ht),
    Real.rpow_logb (by norm_num) (by norm_num) hp⟩

theorem Estimate.loss_le_one (h : Estimate μ Z S c C) (hc : 0 < c) (hC : 0 < C)
    (hm : 0 < μ.real univ) : c ^ 2 / (4 * C) ≤ 1 := by
  apply le_of_mul_le_mul_right _ hm
  rw [one_mul]
  exact (h.rejected hc hC).trans (measureReal_mono (subset_univ _))

/-- Equation (2) under the probability law for a cell of positive response. -/
theorem Estimate.short_step {ρ : Measure Ω} [IsProbabilityMeasure ρ] (h : Estimate ρ Z S c C)
    (hc : 0 < c) (hC : 0 < C) (hl : l ≤ 1 / 2) :
    ρ.real S ≤ 1 - c ^ 2 / (4 * C) ∧ 0 < cost c C ∧
    (∫ x, keep l S x ∂ρ) ≤ (2 : ℝ) ^ (-cost c C) := by
  obtain ⟨hpos, he⟩ := cost_spec hc hC (h.loss_le_one hc hC (by simp))
  rw [he]
  simpa only [probReal_univ, mul_one] using
    And.intro (h.success hc hC) (And.intro hpos (h.retained hc hC hl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial
end
