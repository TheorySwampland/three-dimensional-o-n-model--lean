module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Update
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Translating one Gaussian coordinate under the observed law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open StatisticalMechanics.FixedCenter.Five.Heat
open MeasureTheory hiding pdf

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W W' : Ω → ι → ℝ}
    {X Y : Ω → ℝ} {A B : ℝ}

open ProbabilityTheory Real

theorem pdf_translate {x x' : ι → ℝ} {i : ι} {u : ℝ} (he : x' i = x i + u)
    (hs : ∀ j, j ≠ i → x' j = x j) (z : ι → ℝ) :
    pdf 1 x' z = exp ((z i - x i) * u - u^2/2) * pdf 1 x z := by
  classical
  let f (x : ι → ℝ) (j : ι) := gaussianPDFReal (x j) ((1 : ℝ)^2).toNNReal (z j)
  have hf : f x' i = exp ((z i - x i) * u - u^2/2) * f x i := by
    unfold f gaussianPDFReal
    rw [he, mul_left_comm (exp _), ← exp_add]
    congr 2
    norm_num
    ring
  have hr : ∏ j ∈ Finset.univ.erase i, f x' j = ∏ j ∈ Finset.univ.erase i, f x j := by
    apply Finset.prod_congr rfl
    intro j hj
    unfold f
    rw [hs j (Finset.mem_erase.mp hj).1]
  change ∏ j, f x' j = _ * ∏ j, f x j
  rw [← Finset.mul_prod_erase _ (f x') (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (f x) (Finset.mem_univ i),hf,hr,mul_assoc]

theorem integral_density (μ : Measure Ω) [IsProbabilityMeasure μ] (hW : Measurable W)
    (F : (ι → ℝ) → ℝ) :
    (∫ z, F z ∂observed μ W 1) = ∫ z, F z * density μ W 1 z := by
  rw [observed_density μ hW zero_lt_one, integral_withDensity_eq_integral_toReal_smul
    (continuous_density μ hW _).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos μ hW zero_lt_one _).le, smul_eq_mul,
    mul_comm (density _ _ _ _)]

theorem integrable_density (μ : Measure Ω) [IsProbabilityMeasure μ] (hW : Measurable W)
    {F : (ι → ℝ) → ℝ} (hF : Test F A) :
    Integrable (fun z => F z * density μ W 1 z) := by
  have := probability_observed μ hW 1
  have hh := hF.integrable (observed μ W 1)
  rw [observed_density μ hW zero_lt_one, integrable_withDensity_iff
    (continuous_density μ hW _).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hh
  simpa only [ENNReal.toReal_ofReal (density_pos μ hW zero_lt_one _).le] using hh

variable {i : ι}

open scoped Classical in
private def shift (W : Ω → ι → ℝ) (i : ι) (u : ℝ) (ω : Ω) (j : ι) : ℝ :=
  W ω j + if j = i then u else 0

omit [Fintype ι] in
private theorem shift_meas (hW : Measurable W) (i : ι) (u : ℝ) :
    Measurable (shift W i u) :=
  Measurable.of_eval fun j => ((measurable_pi_apply j).comp hW).add measurable_const

omit [MeasurableSpace Ω] [Fintype ι] in
private theorem shift_same (W : Ω → ι → ℝ) (u : ℝ) (ω : Ω) (j : ι) (hj : j ≠ i) :
    shift W i u ω j = W ω j := by simp [shift,hj]

private theorem exp_side (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hW : Measurable W) (hi : ∀ ω, |W ω i| ≤ 1) (u : ℝ) (z : ι → ℝ) :
    exp (u * z i) * density μ W 1 z ≤
      exp (|u| + u^2 / 2) * density μ (shift W i u) 1 z := by
  unfold density
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono ((integrable_pdf_left μ hW 1 z).const_mul _)
    ((integrable_pdf_left μ (shift_meas hW i u) 1 z).const_mul _)
  intro ω
  dsimp only
  rw [pdf_translate (show shift W i u ω i = W ω i + u from by simp [shift])
    (shift_same W u ω) z, ← mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_right _ (pdf_nonneg _ _ _)
  rw [exp_le_exp]
  have h := (le_abs_self (W ω i * u)).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg u) (hi ω) : |W ω i * u| ≤ |u|)
  linarith only [h]

def expCost (k : ℝ) : ℝ := 2 * exp (|k| + k^2/2)

/-- A Gaussian coordinate with bounded drift may be exponentially tilted
at a fixed cost when the other factor ignores that coordinate. -/
theorem tilt (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hW : Measurable W) (hi : ∀ ω, |W ω i| ≤ 1)
    {F : (ι → ℝ) → ℝ} (hF : Test F A) (hn : ∀ z, 0 ≤ F z)
    (hs : Ignores i F) (k : ℝ) {Y : (ι → ℝ) → ℝ}
    (hy : ∀ z, 0 ≤ Y z) (hY : ∀ z, Y z ≤ exp (k * |z i|) * F z) :
    (∫ z, Y z ∂observed μ W 1) ≤
      expCost k * ∫ z, F z ∂observed μ W 1 := by
  let D := fun u z => F z * density μ (shift W i u) 1 z
  let c := exp (|k| + k^2/2)
  have hc : 0 ≤ c := (exp_pos _).le
  have hd (u) : Integrable (D u) := integrable_density μ (shift_meas hW _ _) hF
  have he (u) : (∫ z, D u z) = ∫ z, F z ∂observed μ W 1 := by
    rw [← hs.observed_eq μ hF.meas hW (shift_meas hW i u) (shift_same W u),
      integral_density μ (shift_meas hW _ _)]
  rw [integral_density μ hW Y]
  refine (integral_mono_of_nonneg ?_ (((hd k).add (hd (-k))).const_mul c) ?_).trans_eq ?_
  · exact .of_forall fun z => mul_nonneg (hy z) (density_pos μ hW zero_lt_one z).le
  · refine .of_forall fun z => ?_
    refine (mul_le_mul_of_nonneg_right (hY z) (density_pos μ hW zero_lt_one z).le).trans ?_
    change exp (k * |z i|) * F z * density μ W 1 z ≤ c * (D k z + D (-k) z)
    have h : exp (k * |z i|) * density μ W 1 z ≤
        c * (density μ (shift W i k) 1 z + density μ (shift W i (-k)) 1 z) := by
      rw [mul_add]
      rcases le_total 0 (z i) with hz|hz
      · rw [abs_of_nonneg hz]
        exact (exp_side μ hW hi k z).trans (le_add_of_nonneg_right
          (mul_nonneg hc (density_pos μ (shift_meas hW _ _) zero_lt_one z).le))
      · rw [abs_of_nonpos hz,mul_neg,← neg_mul]
        have hh := exp_side μ hW hi (-k) z
        rw [abs_neg, neg_sq] at hh
        exact hh.trans (le_add_of_nonneg_left
          (mul_nonneg hc (density_pos μ (shift_meas hW _ _) zero_lt_one z).le))
    unfold D
    rw [← mul_add, mul_right_comm (exp _) (F z), mul_comm (F z), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (hn z)
  · rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add (hd _) (hd _),he,he,expCost]
    unfold c
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
end
