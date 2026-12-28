module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable
import ONModel3D.StatisticalMechanics.FiniteVolume
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Triangle inequality for free-box predictions

The outer expectation averages the absolute inner Gibbs expectation.
One summand may be an unbounded measurable response. The other will be a
bounded observable, usually the reference template.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open NonGaussian Filter MeasureTheory StatisticalMechanics

/-- Homogeneity of the free prediction, including negative coefficients. -/
theorem prediction_smul (a : ℝ) (X : Observable) (n : ℕ) :
    prediction (a • X) n = |a| * prediction X n := by
  simp only [prediction, ← integral_patternLaw, Pi.smul_apply, smul_eq_mul, integral_const_mul,
    abs_mul]

private theorem abs_sub_integral {P : Type} [MeasurableSpace P] {μ : Measure P}
    {F G : P → ℝ} (h : Integrable (F - G) μ) :
    |(∫ x, F x ∂μ) - ∫ x, G x ∂μ| ≤ |∫ x, (F - G) x ∂μ| := by
  by_cases hG : Integrable G μ
  · have hF : Integrable F μ := by simpa only [sub_add_cancel] using h.add hG
    rw [integral_sub' hF hG]
  · have hF : ¬Integrable F μ := fun hf =>
      hG (by simpa only [sub_sub_cancel] using hf.sub h)
    rw [integral_undef hF, integral_undef hG, sub_zero, abs_zero]
    exact abs_nonneg _

private def conditional (X : Observable) (Λ : Finset Site) (σ : SpinConfiguration 2) : ℝ :=
  finiteExpectation betaChi Λ (fun x => (σ x).val) (fun ξ => X (fillRegion Λ σ ξ))

private theorem measurable_conditional {X : Observable} (hX : Measurable X) (Λ : Finset Site) :
    Measurable (conditional X Λ) := by
  have hd : Measurable (fun p : SpinConfiguration 2 × Pattern 2 Λ =>
      ONModel3D.weight betaChi Λ (fun x => (p.1 x).val) p.2) :=
    (continuous_weight_param continuous_const (continuous_pi fun i =>
      ((continuous_apply i).comp continuous_fst).subtypeVal) continuous_snd).measurable
  have hf : Measurable (fun p : SpinConfiguration 2 × Pattern 2 Λ =>
      X (fillRegion Λ p.1 p.2)) :=
    hX.comp (continuous_fillRegion Λ).measurable
  exact ((hf.mul hd).stronglyMeasurable.integral_prod_right' (ν := reference 2 Λ)).measurable.div
    (hd.stronglyMeasurable.integral_prod_right' (ν := reference 2 Λ)).measurable

private theorem conditional_bound {Y : Observable} {C : ℝ} (hY : ∀ σ, |Y σ| ≤ C)
    (Λ : Finset Site) (σ : SpinConfiguration 2) : |conditional Y Λ σ| ≤ C := by
  unfold conditional
  rw [← integral_patternLaw, ← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le_const (C := C) ?_)
  · rw [probReal_univ, mul_one]
  filter_upwards with η
  rw [Real.norm_eq_abs]
  exact hY _

private theorem conditional_add {Y : Observable} (hY : IsBoundedObservable Y)
    (X : Observable) (Λ : Finset Site) (σ : SpinConfiguration 2) :
    |conditional (X + Y) Λ σ - conditional X Λ σ| ≤ |conditional Y Λ σ| := by
  let μ := (patternLaw betaChi Λ (fun x => (σ x).val)).toMeasure
  let A := fun η => X (fillRegion Λ σ η)
  let B := fun η => Y (fillRegion Λ σ η)
  obtain ⟨C, hC⟩ := hY.2
  have hB : Integrable B μ := by
    refine Integrable.of_bound (hY.1.comp (continuous_fill Λ σ).measurable).aestronglyMeasurable C ?_
    filter_upwards with η
    rw [Real.norm_eq_abs]
    exact hC _
  have hsub : Integrable ((A + B) - A) μ := by rwa [add_sub_cancel_left]
  have hh := abs_sub_integral hsub
  rw [add_sub_cancel_left] at hh
  simp only [conditional, ← integral_patternLaw]
  exact hh

/-- The perturbation of the prediction is bounded by the prediction of
the perturbation. Only the perturbation needs a pointwise bound. -/
theorem abs_prediction_add_sub_le {X Y : Observable}
    (hX : Measurable X) (hY : IsBoundedObservable Y) (n : ℕ) :
    |prediction (X + Y) n - prediction X n| ≤ prediction Y n := by
  let Λ := box (n - 1)
  let μ := (patternLaw (N := 2) betaChi (box (4 * n)) 0).toMeasure
  let σ := fillRegion (box (4 * n)) (exterior (N := 2) 0)
  let P := fun (Z : Observable) η => |conditional Z Λ (σ η)|
  have hm (Z : Observable) (hZ : Measurable Z) : Measurable (P Z) :=
    continuous_abs.measurable.comp ((measurable_conditional hZ Λ).comp
      (continuous_fill _ _).measurable)
  obtain ⟨C, hC⟩ := hY.2
  have hi : Integrable (P Y) μ := by
    refine Integrable.of_bound (hm Y hY.1).aestronglyMeasurable C ?_
    filter_upwards with η
    simp only [P, Real.norm_eq_abs, abs_abs]
    exact conditional_bound hC _ _
  have hb : ∀ᵐ η ∂μ, ‖(P (X + Y) - P X) η‖ ≤ P Y η := by
    filter_upwards with η
    rw [Real.norm_eq_abs, Pi.sub_apply]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (conditional_add hY X Λ (σ η))
  have hid := hi.mono' ((hm (X + Y) (hX.add hY.1)).sub (hm X hX)).aestronglyMeasurable hb
  have he (Z : Observable) : prediction Z n = ∫ η, P Z η ∂μ :=
    (integral_patternLaw _ _ _ _).symm
  rw [he, he, he]
  apply (abs_sub_integral hid).trans
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hi hb

theorem prediction_add_le_of_measurable {X Y : Observable}
    (hX : Measurable X) (hY : IsBoundedObservable Y) (n : ℕ) :
    prediction (X + Y) n ≤ prediction X n + prediction Y n :=
  sub_le_iff_le_add'.mp (abs_le.mp (abs_prediction_add_sub_le hX hY n)).2

theorem prediction_add_le {X Y : Observable}
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (n : ℕ) :
    prediction (X + Y) n ≤ prediction X n + prediction Y n :=
  prediction_add_le_of_measurable hX.1 hY n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
