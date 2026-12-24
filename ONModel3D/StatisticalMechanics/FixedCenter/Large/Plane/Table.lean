module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Second
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Ring

/-! The second derivative of the logarithmic integral at the zero table and the
resulting lower bound for every real table,
continuity/density-energy.md, lines 122–140. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory PhaseDiagram

variable {I E : Type} [Fintype I] [Fintype E]

/-- The contact term minus the square of the current for a table of small angles. -/
def tableCurvature (q : E → XY.Charge I) (A a : E → ℝ) : ℝ :=
  XY.angleAverage q A 1 (fun x => ∑ e, A e * (a e)^2 * XY.re (q e x)) -
    XY.angleAverage q A 1 (fun x => (∑ e, A e * a e * XY.im (q e x))^2)

/-- A sum over the edges with coefficients depending on the size of the table. -/
private def edgeSum (c : E → ℝ → ℝ) (r : E → (I → Circle) → ℝ) (t : ℝ) (x : I → Circle) : ℝ :=
  ∑ e, c e t * r e x

omit [Fintype I] in
private theorem continuous_edgeSum {c : E → ℝ → ℝ} {r : E → (I → Circle) → ℝ}
    (hc : ∀ e, Continuous (c e)) (hr : ∀ e, Continuous (r e)) :
    Continuous (Function.uncurry (edgeSum c r)) :=
  continuous_finsetSum _ fun e _ => ((hc e).comp continuous_fst).mul ((hr e).comp continuous_snd)

omit [Fintype I] in
private theorem edgeSum_deriv {c c' : E → ℝ → ℝ} (r : E → (I → Circle) → ℝ)
    (h : ∀ e t, HasDerivAt (c e) (c' e t) t) (t : ℝ) (x : I → Circle) :
    HasDerivAt (fun s => edgeSum c r s x) (edgeSum c' r t x) t :=
  HasDerivAt.fun_sum fun e _ => (h e t).mul_const _

omit [Fintype I] in
theorem re_tableWeight (q : E → XY.Charge I) (A a : E → ℝ) (x : I → Circle) :
    (tableWeight q A a x).re = Real.exp (∑ e, A e * Real.cosh (a e) * XY.re (q e x)) *
      Real.cos (∑ e, A e * Real.sinh (a e) * XY.im (q e x)) := by
  have hr : (∑ e, (A e : ℂ) * shifted (q e) (a e) x).re =
      ∑ e, A e * Real.cosh (a e) * XY.re (q e x) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Complex.re_ofReal_mul, mul_assoc]
    simp only [shifted, Complex.sub_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im,
      neg_zero, sub_zero]
  have hi : (∑ e, (A e : ℂ) * shifted (q e) (a e) x).im =
      -∑ e, A e * Real.sinh (a e) * XY.im (q e x) := by
    rw [Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Complex.im_ofReal_mul, mul_assoc]
    simp only [shifted, Complex.sub_im, Complex.ofReal_re, Complex.I_mul_im, Complex.ofReal_im,
      zero_sub, mul_neg]
  rw [tableWeight, Complex.exp_re, hr, hi, Real.cos_neg]

theorem re_tablePartition (q : E → XY.Charge I) (A a : E → ℝ) :
    (tablePartition q A a).re = ∫ x, (tableWeight q A a x).re ∂XY.product I :=
  (integral_re ((continuous_tableWeight q A a).integrable_of_hasCompactSupport
    (.of_compactSpace _))).symm

theorem curvature_bounds (q : E → XY.Charge I) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e) (a : E → ℝ) :
    0 ≤ tableCurvature q A a ∧ tableCurvature q A a / 2 ≤
      Real.log ((tablePartition q A a).re / XY.partition q A 1) := by
  let R (e : E) (x : I → Circle) := XY.re (q e x)
  let M (e : E) (x : I → Circle) := XY.im (q e x)
  have hR (e : E) : Continuous (R e) := XY.continuous_re.comp (map_continuous (q e))
  have hM (e : E) : Continuous (M e) := XY.continuous_im.comp (map_continuous (q e))
  let C := edgeSum (fun e t => A e * Real.cosh (t * a e)) R
  let C₁ := edgeSum (fun e t => A e * a e * Real.sinh (t * a e)) R
  let C₂ := edgeSum (fun e t => A e * (a e)^2 * Real.cosh (t * a e)) R
  let D := edgeSum (fun e t => A e * Real.sinh (t * a e)) M
  let D₁ := edgeSum (fun e t => A e * a e * Real.cosh (t * a e)) M
  let D₂ := edgeSum (fun e t => A e * (a e)^2 * Real.sinh (t * a e)) M
  have hch (e : E) (t : ℝ) : HasDerivAt (fun s => Real.cosh (s * a e)) (Real.sinh (t * a e) * a e) t :=
    (((hasDerivAt_id t).mul_const (a e)).cosh).congr_deriv (by simp)
  have hsh (e : E) (t : ℝ) : HasDerivAt (fun s => Real.sinh (s * a e)) (Real.cosh (t * a e) * a e) t :=
    (((hasDerivAt_id t).mul_const (a e)).sinh).congr_deriv (by simp)
  have cc (k : ℝ) (e : E) : Continuous (fun t => k * Real.cosh (t * a e)) :=
    continuous_const.mul (Real.continuous_cosh.comp (continuous_id.mul continuous_const))
  have cs (k : ℝ) (e : E) : Continuous (fun t => k * Real.sinh (t * a e)) :=
    continuous_const.mul (Real.continuous_sinh.comp (continuous_id.mul continuous_const))
  have hC : Continuous (Function.uncurry C) := continuous_edgeSum (fun e => cc _ e) hR
  have hC₁ : Continuous (Function.uncurry C₁) := continuous_edgeSum (fun e => cs _ e) hR
  have hC₂ : Continuous (Function.uncurry C₂) := continuous_edgeSum (fun e => cc _ e) hR
  have hD : Continuous (Function.uncurry D) := continuous_edgeSum (fun e => cs _ e) hM
  have hD₁ : Continuous (Function.uncurry D₁) := continuous_edgeSum (fun e => cc _ e) hM
  have hD₂ : Continuous (Function.uncurry D₂) := continuous_edgeSum (fun e => cs _ e) hM
  have dC (t : ℝ) (x) : HasDerivAt (fun s => C s x) (C₁ t x) t := edgeSum_deriv R
    (fun e t => ((hch e t).const_mul (A e)).congr_deriv (by ring)) t x
  have dC₁ (t : ℝ) (x) : HasDerivAt (fun s => C₁ s x) (C₂ t x) t := edgeSum_deriv R
    (fun e t => ((hsh e t).const_mul (A e * a e)).congr_deriv (by ring)) t x
  have dD (t : ℝ) (x) : HasDerivAt (fun s => D s x) (D₁ t x) t := edgeSum_deriv M
    (fun e t => ((hsh e t).const_mul (A e)).congr_deriv (by ring)) t x
  have dD₁ (t : ℝ) (x) : HasDerivAt (fun s => D₁ s x) (D₂ t x) t := edgeSum_deriv M
    (fun e t => ((hch e t).const_mul (A e * a e)).congr_deriv (by ring)) t x
  let F (t : ℝ) (x : I → Circle) := Real.exp (C t x) * Real.cos (D t x)
  let F₁ (t : ℝ) (x : I → Circle) :=
    Real.exp (C t x) * (C₁ t x * Real.cos (D t x) - D₁ t x * Real.sin (D t x))
  let F₂ (t : ℝ) (x : I → Circle) := Real.exp (C t x) *
    ((C₁ t x)^2 * Real.cos (D t x) + C₂ t x * Real.cos (D t x) - 2 * C₁ t x * D₁ t x * Real.sin (D t x) -
      (D₁ t x)^2 * Real.cos (D t x) - D₂ t x * Real.sin (D t x))
  have hF : Continuous (Function.uncurry F) := hC.rexp.mul (Real.continuous_cos.comp hD)
  have hF₁ : Continuous (Function.uncurry F₁) := hC.rexp.mul
    ((hC₁.mul (Real.continuous_cos.comp hD)).sub (hD₁.mul (Real.continuous_sin.comp hD)))
  have hF₂ : Continuous (Function.uncurry F₂) := hC.rexp.mul
    (((((hC₁.pow 2).mul (Real.continuous_cos.comp hD)).add
      (hC₂.mul (Real.continuous_cos.comp hD))).sub
        (((continuous_const.mul hC₁).mul hD₁).mul (Real.continuous_sin.comp hD))).sub
          ((hD₁.pow 2).mul (Real.continuous_cos.comp hD)) |>.sub
            (hD₂.mul (Real.continuous_sin.comp hD)))
  have dF (t : ℝ) (x) : HasDerivAt (fun s => F s x) (F₁ t x) t :=
    ((dC t x).exp.fun_mul (dD t x).cos).congr_deriv (by unfold F₁; ring)
  have dF₁ (t : ℝ) (x) : HasDerivAt (fun s => F₁ s x) (F₂ t x) t :=
    ((dC t x).exp.fun_mul (((dC₁ t x).fun_mul (dD t x).cos).fun_sub
      ((dD₁ t x).fun_mul (dD t x).sin))).congr_deriv (by unfold F₂; ring)
  have hs {G : ℝ → (I → Circle) → ℝ} (hG : Continuous (Function.uncurry G)) (t : ℝ) :
      Continuous (G t) := hG.comp (continuous_const.prodMk continuous_id)
  let Z := XY.partition q A 1
  have hZ : 0 < Z := XY.partition_pos _ _ _
  let f (t : ℝ) := (∫ x, F t x ∂XY.product I) / Z
  let f₁ (t : ℝ) := (∫ x, F₁ t x ∂XY.product I) / Z
  have d0 (t : ℝ) : HasDerivAt f (f₁ t) t :=
    (Infrared.hasDerivAt_integral_compact (μ := XY.product I) F F₁ (hs hF) hF₁ dF t).div_const Z
  have d1 : HasDerivAt f₁ ((∫ x, F₂ 0 x ∂XY.product I) / Z) 0 :=
    (Infrared.hasDerivAt_integral_compact (μ := XY.product I) F₁ F₂ (hs hF₁) hF₂ dF₁ 0).div_const Z
  have hval (t : ℝ) : (∫ x, F t x ∂XY.product I) = (tablePartition q A (fun e => t * a e)).re := by
    rw [re_tablePartition]
    exact integral_congr_ae (ae_of_all _ fun x => (re_tableWeight q A _ x).symm)
  have hC0 (x : I → Circle) : C 0 x = ∑ e, A e * XY.re (q e x) := by simp [C, edgeSum, R]
  have hC10 (x : I → Circle) : C₁ 0 x = 0 := by simp [C₁, edgeSum]
  have hD0 (x : I → Circle) : D 0 x = 0 := by simp [D, edgeSum]
  have hw (x : I → Circle) : XY.angleWeight q A 1 x = Real.exp (∑ e, A e * XY.re (q e x)) := by
    simp [XY.angleWeight]
  have h0 : f 0 = 1 := by
    have h : (∫ x, F 0 x ∂XY.product I) = Z := integral_congr_ae (ae_of_all _ fun x => by
      simp only [F, hC0, hD0, Real.cos_zero, mul_one, hw])
    change (∫ x, F 0 x ∂XY.product I) / Z = 1
    rw [h, div_self hZ.ne']
  have h1 : f₁ 0 = 0 := by
    change (∫ x, F₁ 0 x ∂XY.product I) / Z = 0
    simp [F₁, hC10, hD0]
  have hf (t : ℝ) : f t = (tablePartition q A (fun e => t * a e)).re / Z := by
    change (∫ x, F t x ∂XY.product I) / Z = _
    rw [hval]
  have hp1 (t : ℝ) : 1 ≤ f t := by
    rw [hf]
    exact (one_le_div hZ).mpr (partition_le_table q hA _)
  have hp (t : ℝ) : 0 < f t := zero_lt_one.trans_le (hp1 t)
  have hd (t : ℝ) : f t ^ 4 ≤ f (2*t) := by
    have h := tablePartition_double q hA (fun e => t * a e)
    simp only [← mul_assoc] at h
    rw [hf, hf, div_pow, div_le_div_iff₀ (pow_pos hZ 4) hZ]
    calc
      _ ≤ (Z^3 * (tablePartition q A (fun e => 2 * t * a e)).re) * Z :=
        mul_le_mul_of_nonneg_right h hZ.le
      _ = _ := by ring
  have hc : (∫ x, F₂ 0 x ∂XY.product I) / Z = tableCurvature q A a := by
    have hi {K : (I → Circle) → ℝ} (hK : Continuous K) : Integrable K (XY.product I) :=
      hK.integrable_of_hasCompactSupport (.of_compactSpace _)
    have k1 : Continuous (fun x => (∑ e, A e * (a e)^2 * XY.re (q e x)) * XY.angleWeight q A 1 x) :=
      (continuous_finsetSum _ fun e _ => continuous_const.mul (hR e)).mul
        (XY.continuous_angleWeight _ _ _)
    have k2 : Continuous (fun x => (∑ e, A e * a e * XY.im (q e x))^2 * XY.angleWeight q A 1 x) :=
      ((continuous_finsetSum _ fun e _ => continuous_const.mul (hM e)).pow 2).mul
        (XY.continuous_angleWeight _ _ _)
    rw [tableCurvature, XY.angleAverage, XY.angleAverage, ← sub_div, ← integral_sub (hi k1) (hi k2)]
    refine congrArg (· / Z) (integral_congr_ae (ae_of_all _ fun x => ?_))
    simp only [F₂, hC10, hD0, hC0, Real.cos_zero, Real.sin_zero, hw]
    simp only [C₂, D₁, edgeSum, zero_mul, Real.cosh_zero, mul_one, R, M]
    ring
  have h := quadratic_le_log d0 d1 h0 h1 hp hd 1
  rw [hc, hf] at h
  exact ⟨hc ▸ second_nonneg d0 d1 h0 h1 hp1,by simpa using h⟩

/-- The lower bound for the logarithm of the normalized integral. -/
theorem half_curvature_le (q : E → XY.Charge I) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e) (a : E → ℝ) :
    tableCurvature q A a / 2 ≤
      Real.log ((tablePartition q A a).re / XY.partition q A 1) := (curvature_bounds q hA a).2

theorem tableCurvature_nonneg (q : E → XY.Charge I) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e)
    (a : E → ℝ) : 0 ≤ tableCurvature q A a := (curvature_bounds q hA a).1

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
