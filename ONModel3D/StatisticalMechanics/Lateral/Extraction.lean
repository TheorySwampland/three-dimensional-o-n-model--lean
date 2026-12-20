module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extract a bound on the sum of squared expectations from the variational
inequality in os/vector/surface.md, lines 75–88 and ising-ii/lateral.md, lines 18–28. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory

def extractionConstant (M C ε : ℝ) : ℝ := 2 * (1 + M / ε + 2 * (C + 2 * M^2))

theorem extractionConstant_nonneg {M C ε : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hε : 0 < ε) :
    0 ≤ extractionConstant M C ε := by
  unfold extractionConstant
  positivity

private theorem small_log {v : ℝ} (hv : |v| ≤ 1/2) :
    |Real.log (1 + v)| ≤ 1 ∧ v - 2 * v^2 ≤ Real.log (1 + v) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hv
  have hp : 0 < 1 + v := by linarith
  have hi : (1 + v)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
  have h := Real.one_sub_inv_le_log_of_pos hp
  refine ⟨abs_le.mpr ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hp]⟩, ?_⟩
  have he : v - (1 - (1 + v)⁻¹) = (1 + v)⁻¹ * v^2 := by field_simp; ring
  linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg v)]

variable {ι X : Type*} [MeasurableSpace X]

private theorem integral_log_lower (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ}
    {t M : ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ M) (ht : ∀ x, |t * f x| ≤ 1/2) :
    Integrable (fun x => Real.log (1 + t * f x)) μ ∧
      t * (∫ x, f x ∂μ) - 2 * M^2 * t^2 ≤ ∫ x, Real.log (1 + t * f x) ∂μ := by
  have hi : Integrable f μ :=
    (integrable_const M).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hb x)
  have hm' : Measurable (fun x => Real.log (1 + t * f x)) :=
    (measurable_const.add (measurable_const.mul hm)).log
  have hj : Integrable (fun x => Real.log (1 + t * f x)) μ :=
    (integrable_const (1 : ℝ)).mono' hm'.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact (small_log (ht x)).1)
  refine ⟨hj, ?_⟩
  calc
    _ = ∫ x, t * f x - 2 * M^2 * t^2 ∂μ := by
      rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul]
      simp
    _ ≤ _ := by
      refine integral_mono ((hi.const_mul _).sub (integrable_const _)) hj fun x => ?_
      have hs : f x ^ 2 ≤ M^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
      refine le_trans (sub_le_sub_left ?_ _) (small_log (ht x)).2
      rw [mul_pow, mul_comm (t^2), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Rescale each expectation by the same factor. The denominator ensures
admissibility of the coefficients and absorbs both quadratic error terms. -/
theorem sum_sq_integral_le (I : Finset ι) (μ : Measure X) [IsProbabilityMeasure μ]
    (F : ι → X → ℝ) {M C ε E : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hε : 0 < ε)
    (hm : ∀ i ∈ I, Measurable (F i)) (hb : ∀ i ∈ I, ∀ x, |F i x| ≤ M)
    (hlog : ∀ t : ι → ℝ, (∀ i ∈ I, |t i| ≤ ε) →
      (∫ x, ∑ i ∈ I, Real.log (1 + t i * F i x) ∂μ) ≤ C * (∑ i ∈ I, (t i)^2) + E) :
    (∑ i ∈ I, (∫ x, F i x ∂μ)^2) ≤ extractionConstant M C ε * E := by
  let A := 1 + M / ε + 2 * (C + 2 * M^2)
  have hA : 0 < A := by unfold A; positivity
  have hε' : M / A ≤ ε := by
    rw [div_le_iff₀ hA, mul_comm, ← div_le_iff₀ hε]
    unfold A
    linarith [sq_nonneg M]
  have hsmall : M^2 / A ≤ 1/2 := by
    rw [div_le_iff₀ hA]
    unfold A
    linarith [div_nonneg hM hε.le, sq_nonneg M]
  let t (i : ι) := (∫ x, F i x ∂μ) / A
  have ht (i : ι) (hi : i ∈ I) : |t i| ≤ M / A := by
    have hu : |∫ x, F i x ∂μ| ≤ M := by
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := μ) (f := F i) (C := M)
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb i hi x)
    unfold t
    rw [abs_div, abs_of_pos hA]
    exact div_le_div_of_nonneg_right hu hA.le
  have hv (i : ι) (hi : i ∈ I) (x : X) : |t i * F i x| ≤ 1/2 := by
    rw [abs_mul]
    refine (mul_le_mul (ht i hi) (hb i hi x) (abs_nonneg _) (div_nonneg hM hA.le)).trans ?_
    rwa [div_mul_eq_mul_div, ← sq]
  have he (i : ι) : (∫ x, F i x ∂μ) = A * t i := (mul_div_cancel₀ _ hA.ne').symm
  have H := hlog t (fun i hi => (ht i hi).trans hε')
  rw [integral_finsetSum I (fun i hi => (integral_log_lower μ (hm i hi) (hb i hi) (hv i hi)).1)]
    at H
  have hsum : (A/2 + C) * (∑ i ∈ I, (t i)^2) ≤ C * (∑ i ∈ I, (t i)^2) + E := by
    refine le_trans ?_ H
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    refine le_trans ?_ (integral_log_lower μ (hm i hi) (hb i hi) (hv i hi)).2
    rw [he i]
    have hcoeff : A/2 + C ≤ A - 2 * M^2 := by
      unfold A
      linarith [div_nonneg hM hε.le]
    exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (t i))).trans_eq (by ring)
  calc
    _ = 2 * A * (A/2 * (∑ i ∈ I, (t i)^2)) := by
      simp only [he, mul_pow, ← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hsum]) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
