module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Law
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Almost every path of an orbit law has all exponential moments and a finite
square integral, continuity/orbit-score.md, section 1. The maxima on unit
intervals have the same second moment, so they grow slowly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory Set
open scoped ENNReal

variable {a : ℝ} {P : Measure Path} [IsProbabilityMeasure P]


theorem integrable_gauss (ha : 0 < a) (x : ℝ) :
    Integrable fun s : ℝ => Real.exp (-(a * s ^ 2) / 2) * Real.exp (x * s) := by
  have h := (integrable_cexp_quadratic' (b := (-(a / 2) : ℝ)) (by simpa using ha) x 0).re
  refine h.congr (ae_of_all _ fun s => ?_)
  simp only [← Real.exp_add]
  have : ((-(a / 2) : ℝ) : ℂ) * (s : ℂ) ^ 2 + x * s + 0 =
      ((-(a * s ^ 2) / 2 + x * s : ℝ) : ℂ) := by push_cast; ring
  simp only [this]
  exact Complex.exp_ofReal_re _

omit [IsProbabilityMeasure P] in
/-- One exponential moment. -/
theorem IsOrbitLaw.ae_integrable [SFinite P] (h : IsOrbitLaw a P) (ha : 0 < a) (x : ℝ) :
    ∀ᵐ q ∂P, Integrable fun s => q s * Real.exp (x * s) := by
  have hm : Measurable fun p : Path × ℝ => ENNReal.ofReal (p.1 p.2 * Real.exp (x * p.2)) :=
    (measurable_path.mul (by fun_prop)).ennreal_ofReal
  have h1 : ∫⁻ q, (∫⁻ s, ENNReal.ofReal (q s * Real.exp (x * s))) ∂P ≠ ∞ := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have h2 (s : ℝ) : ∫⁻ q, ENNReal.ofReal (q s * Real.exp (x * s)) ∂P =
        ENNReal.ofReal (Real.exp (-(a * s ^ 2) / 2) * Real.exp (x * s)) := by
      simp only [ENNReal.ofReal_mul' (Real.exp_nonneg (x * s))]
      rw [lintegral_mul_const _ (ContinuousMap.measurable_eval s).ennreal_ofReal, h.lintegral_eval]
    simp only [h2]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gauss ha x)
      (ae_of_all _ fun s => by positivity)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top hm.lintegral_prod_right' h1, h.pos] with q hq hp
  refine ⟨(by fun_prop : Continuous fun s => q s * Real.exp (x * s)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s => (mul_pos (hp s) (Real.exp_pos _)).le)]
  exact hq

omit [IsProbabilityMeasure P] in
/-- All exponential moments together. -/
theorem IsOrbitLaw.ae_integrable_exp [SFinite P] (h : IsOrbitLaw a P) (ha : 0 < a) :
    ∀ᵐ q ∂P, ∀ x : ℝ, Integrable fun s => q s * Real.exp (x * s) := by
  filter_upwards [ae_all_iff.mpr fun n : ℤ => h.ae_integrable ha n, h.pos] with q hq hp x
  refine ((hq ⌈x⌉).add (hq ⌊x⌋)).mono'
    (by fun_prop : Continuous fun s => q s * Real.exp (x * s)).aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  have h0 := hp s
  rw [Real.norm_of_nonneg (mul_pos h0 (Real.exp_pos _)).le]
  change _ ≤ q s * Real.exp (⌈x⌉ * s) + q s * Real.exp (⌊x⌋ * s)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  rcases le_total 0 s with hs | hs
  · have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Int.le_ceil x) hs)
    linarith [Real.exp_pos (⌊x⌋ * s)]
  · have := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (Int.floor_le x) hs)
    linarith [Real.exp_pos (⌈x⌉ * s)]

theorem summable_exp_abs : Summable fun n : ℤ => Real.exp (-|(n : ℝ)|) := by
  refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using Real.summable_exp_neg_nat

/-- The path grows at most like `exp |s|` in square mean over unit intervals. -/
theorem IsOrbitLaw.ae_growth (h : IsOrbitLaw a P) :
    ∀ᵐ q ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, q s ≤ C * (Real.exp s + Real.exp (-s)) := by
  let w (n : ℤ) (q : Path) : ℝ≥0∞ :=
    ENNReal.ofReal (q n ^ 2) * ENNReal.ofReal (peak (rebase n q) ^ 2)
  have hpm : Measurable fun q : Path => ENNReal.ofReal (peak q ^ 2) :=
    (continuous_peak.measurable.pow_const 2).ennreal_ofReal
  have hw (n : ℤ) : Measurable (w n) :=
    ((ContinuousMap.measurable_eval (n:ℝ)).pow_const 2).ennreal_ofReal.mul
      (hpm.comp (measurable_rebase n))
  have h1 : ∫⁻ q, ∑' n : ℤ, ENNReal.ofReal (Real.exp (-|(n : ℝ)|)) * w n q ∂P ≠ ∞ := by
    rw [lintegral_tsum fun n => ((hw n).const_mul _).aemeasurable]
    have h2 (n : ℤ) : ∫⁻ q, ENNReal.ofReal (Real.exp (-|(n : ℝ)|)) * w n q ∂P =
        ENNReal.ofReal (Real.exp (-|(n : ℝ)|)) * ∫⁻ q, ENNReal.ofReal (peak q ^ 2) ∂P := by
      rw [lintegral_const_mul _ (hw n), ← h.lintegral_rebase n hpm]
    simp only [h2]
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
      summable_exp_abs]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.moment
  filter_upwards [ae_lt_top (Measurable.tsum fun n => (hw n).const_mul _) h1, h.pos]
    with q hq hp
  set S := ∑' n : ℤ, ENNReal.ofReal (Real.exp (-|(n : ℝ)|)) * w n q with hS
  let C := Real.sqrt (S.toReal * Real.exp 1)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨C, hC, fun s => ?_⟩
  set n := ⌊s⌋ with hn
  have hq0 := hp n
  have h3 : q s ≤ q n * peak (rebase n q) := by
    have h4 := (le_abs_self _).trans (le_peak (rebase n q) (t := s - n)
      ⟨sub_nonneg.mpr (Int.floor_le s), by linarith [Int.lt_floor_add_one s]⟩)
    simp only [rebase, ContinuousMap.coe_mk, add_sub_cancel] at h4
    rwa [div_le_iff₀ hq0, mul_comm] at h4
  have h5 : (q n * peak (rebase n q)) ^ 2 * Real.exp (-|(n : ℝ)|) ≤ S.toReal := by
    have h6 : ENNReal.ofReal (Real.exp (-|(n : ℝ)|)) * w n q ≤ S := _root_.le_tsum
      (fun n : ℤ => ENNReal.ofReal (Real.exp (-|(n : ℝ)|)) * w n q) n
    simp only [w] at h6
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)] at h6
    have h7 := (ENNReal.ofReal_le_iff_le_toReal hq.ne).mp h6
    calc _ = _ := by ring
      _ ≤ _ := h7
  have h8 : q s ^ 2 ≤ S.toReal * Real.exp 1 * Real.exp |s| := by
    have h9 : |(n : ℝ)| ≤ 1 + |s| := by
      have h10 : |(n : ℝ) - s| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [Int.floor_le s, Int.lt_floor_add_one s]
      calc |(n : ℝ)| = |((n : ℝ) - s) + s| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h5
    calc q s ^ 2 ≤ (q n * peak (rebase n q)) ^ 2 := by gcongr; exact (hp s).le
      _ ≤ S.toReal * Real.exp |(n : ℝ)| := h5
      _ ≤ S.toReal * Real.exp (1 + |s|) := by gcongr
      _ = _ := by rw [Real.exp_add, mul_assoc]
  have h11 : Real.exp |s| ≤ Real.exp s + Real.exp (-s) := by
    rcases abs_cases s with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      linarith [Real.exp_pos s, Real.exp_pos (-s)]
  have h12 : 1 ≤ Real.exp |s| := Real.one_le_exp (abs_nonneg s)
  refine (Real.le_sqrt_of_sq_le h8).trans ?_
  rw [Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h11) hC
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

/-- The square of almost every path is integrable. -/
theorem IsOrbitLaw.ae_integrable_square (h : IsOrbitLaw a P) (ha : 0 < a) :
    ∀ᵐ q ∂P, Integrable fun s => q s ^ 2 := by
  filter_upwards [h.ae_growth, h.ae_integrable_exp ha, h.pos] with q ⟨C, hC, hg⟩ hi hp
  refine (((hi 1).add (hi (-1))).const_mul C).mono'
    (by fun_prop : Continuous fun s => q s ^ 2).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  refine (mul_le_mul_of_nonneg_left (hg s) (hp s).le).trans (le_of_eq ?_)
  simp only [Pi.add_apply, one_mul, neg_mul]
  ring

theorem energy_pos {q : Path} (hp : ∀ t, 0 < q t) (hi : Integrable fun s => q s ^ 2) :
    0 < energy q :=
  integral_pos_of_integrable_nonneg_ne_zero (by fun_prop) hi (fun s => sq_nonneg _)
    (x := 0) (pow_ne_zero 2 (hp 0).ne')

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
