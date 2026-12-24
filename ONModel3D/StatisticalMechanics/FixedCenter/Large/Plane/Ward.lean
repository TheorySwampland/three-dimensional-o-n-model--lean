module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bracket
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! The common rotation of all angles in the plane. Only the field terms change,
which gives the row sums of the transverse pair and of the three-point
function, uniform-phase-diagram/arm/rotation.md, (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {σ : I → Spin N} {F G : (I → Circle) → ℝ}

/-- The same rotation at every site. -/
def rotate (t : ℝ) (x : I → Circle) : I → Circle := fun i => Circle.exp t * x i

omit [Fintype I] in
theorem continuous_rotate : Continuous (fun p : ℝ × (I → Circle) => rotate p.1 p.2) :=
  continuous_pi fun i => (Circle.exp.continuous.comp continuous_fst).mul
    ((continuous_apply i).comp continuous_snd)

theorem re_exp_mul (t : ℝ) (z : Circle) :
    XY.re (Circle.exp t * z) = Real.cos t * XY.re z - Real.sin t * XY.im z := by
  rw [XY.real_mul]
  simp [XY.re, XY.im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem im_exp_mul (t : ℝ) (z : Circle) :
    XY.im (Circle.exp t * z) = Real.sin t * XY.re z + Real.cos t * XY.im z := by
  simp only [XY.re, XY.im, Circle.coe_mul, Circle.coe_exp, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

theorem hasDerivAt_re (t : ℝ) (z : Circle) :
    HasDerivAt (fun r => XY.re (Circle.exp r * z)) (-XY.im (Circle.exp t * z)) t := by
  simp only [re_exp_mul, im_exp_mul]
  convert ((Real.hasDerivAt_cos t).mul_const (XY.re z)).sub
    ((Real.hasDerivAt_sin t).mul_const (XY.im z)) using 1
  ring

theorem hasDerivAt_im (t : ℝ) (z : Circle) :
    HasDerivAt (fun r => XY.im (Circle.exp r * z)) (XY.re (Circle.exp t * z)) t := by
  simp only [re_exp_mul, im_exp_mul]
  convert ((Real.hasDerivAt_sin t).mul_const (XY.re z)).add
    ((Real.hasDerivAt_cos t).mul_const (XY.im z)) using 1
  ring

/-- The derivative of a function along the common rotation. -/
def Along (F G : (I → Circle) → ℝ) : Prop :=
  ∀ (t : ℝ) (x : I → Circle), HasDerivAt (fun r => F (rotate r x)) (G (rotate t x)) t

theorem integral_along (hF : Continuous F) (hG : Continuous G) (hd : Along F G) :
    (∫ x, G x ∂XY.product I) = 0 := by
  have h := Infrared.hasDerivAt_integral_compact (μ := XY.product I)
    (fun t x => F (rotate t x)) (fun t x => G (rotate t x))
    (fun t => hF.comp (continuous_rotate.comp (continuous_const.prodMk continuous_id)))
    (hG.comp continuous_rotate) hd 0
  have hc (t : ℝ) : (∫ x, F (rotate t x) ∂XY.product I) = ∫ x, F x ∂XY.product I :=
    integral_mul_left_eq_self (μ := XY.product I) F (fun _ => Circle.exp t)
  simp only [hc] at h
  have h0 (x : I → Circle) : rotate 0 x = x := by
    funext i
    simp [rotate]
  simp only [h0] at h
  exact h.unique (hasDerivAt_const _ _)

theorem along_weight (A : E ⊕ I → ℝ) :
    Along (XY.angleWeight (charge u v) A 1)
      (fun x => (-∑ i, A (.inr i) * XY.im (x i)) * XY.angleWeight (charge u v) A 1 x) := by
  intro t x
  have he (r : ℝ) : XY.angleWeight (charge u v) A 1 (rotate r x) =
      Real.exp ((∑ e, A (.inl e) * XY.re (x (u e) / x (v e))) +
        ∑ i, A (.inr i) * XY.re (Circle.exp r * x i)) := by
    rw [XY.angleWeight, Fintype.sum_sum_type]
    simp [rotate]
  simp only [he]
  have hs : HasDerivAt (fun r => ∑ i, A (.inr i) * XY.re (Circle.exp r * x i))
      (∑ i, A (.inr i) * -XY.im (Circle.exp t * x i)) t :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_re t (x i)).const_mul _
  convert (hs.const_add _).exp using 1
  simp only [mul_neg, Finset.sum_neg_distrib, rotate]
  ring

/-- The Ward identity for the conditional law. -/
theorem bracket_along (hF : Continuous F) (hG : Continuous G) (hd : Along F G) :
    bracket a b u v J h σ G =
      ∑ j, h j * radius a b (σ j) * bracket a b u v J h σ (fun x => F x * XY.im (x j)) := by
  let A := coupling a b u v J h σ
  let W := XY.angleWeight (charge u v) A 1
  have hw : Continuous W := XY.continuous_angleWeight _ _ _
  have hs : Continuous (fun x : I → Circle => ∑ i, A (.inr i) * XY.im (x i)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_im i)
  have hz := integral_along (F := fun x => F x * W x)
    (G := fun x => G x * W x + F x * ((-∑ i, A (.inr i) * XY.im (x i)) * W x))
    (hF.mul hw) ((hG.mul hw).add (hF.mul (hs.neg.mul hw)))
    (fun t x => (hd t x).mul (along_weight A t x))
  have hi {K : (I → Circle) → ℝ} (hK : Continuous K) : Integrable K (XY.product I) :=
    hK.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ha := integral_add (hi (K := fun x => G x * W x) (hG.mul hw))
    (hi (K := fun x => F x * ((-∑ i, A (.inr i) * XY.im (x i)) * W x)) (hF.mul (hs.neg.mul hw)))
  rw [ha] at hz
  have he : bracket a b u v J h σ G =
      bracket a b u v J h σ (fun x => ∑ j, h j * radius a b (σ j) * (F x * XY.im (x j))) := by
    refine congrArg (· / XY.partition (charge u v) A 1) ?_
    rw [eq_comm, ← sub_eq_zero, ← neg_eq_zero, neg_sub, ← hz, sub_eq_add_neg, ← integral_neg]
    refine congrArg _ (integral_congr_ae (ae_of_all _ fun x => ?_))
    dsimp only
    rw [show (∑ j, h j * radius a b (σ j) * (F x * XY.im (x j))) =
      F x * ∑ i, A (.inr i) * XY.im (x i) by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _]
    change -(F x * _ * W x) = _
    ring
  have hj (j : I) : Continuous (fun x => h j * radius a b (σ j) * (F x * XY.im (x j))) :=
    continuous_const.mul (hF.mul (continuous_im j))
  rw [he, bracket_sum _ hj]
  exact Finset.sum_congr rfl fun j _ => bracket_const_mul _ _

omit [Fintype I] in
theorem along_im (i : I) : Along (fun x => XY.im (x i)) (fun x => XY.re (x i)) :=
  fun t x => hasDerivAt_im t (x i)

omit [Fintype I] in
theorem along_mixed (i k : I) :
    Along (fun x => XY.re (x i) * XY.im (x k)) (fun x => XY.re (x i * x k)) := by
  intro t x
  refine ((hasDerivAt_re t (x i)).fun_mul (hasDerivAt_im t (x k))).congr_deriv ?_
  change _ = XY.re (Circle.exp t * x i * (Circle.exp t * x k))
  rw [XY.real_mul (Circle.exp t * x i)]
  ring

/-- The row sum of the transverse pair. -/
theorem sum_pair (i : I) :
    ∑ j, h j * pair a b u v J h σ i j = magnet a b u v J h σ i := by
  rw [magnet, bracket_along (continuous_im i) (continuous_re i) (along_im i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pair]
  ring

/-- The row sum of the three-point function. -/
theorem sum_triple (i k : I) :
    ∑ j, h j * triple a b u v J h σ i k j = split a b u v J h σ i k := by
  have hc : Continuous (fun x : I → Circle => XY.re (x i) * XY.im (x k)) :=
    (continuous_re i).mul (continuous_im k)
  rw [split, bracket_along hc (continuous_re_mul i k) (along_mixed i k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [triple]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
