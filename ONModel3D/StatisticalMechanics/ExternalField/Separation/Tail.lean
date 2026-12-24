module

public import ONModel3D.StatisticalMechanics.ExternalField.Separation.Weight

/-! A function that is nonnegative on a box and has zero mean for a narrow
Gaussian is small on average around every nearby center. The negative part
lives outside the box, where the weight is exponentially small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open MeasureTheory

namespace Separation

variable {I : Type*} [Fintype I] {s r A : ℝ} {y : I → ℝ} {Φ : (I → ℝ) → ℝ}

theorem square_le_sum (y : I → ℝ) : ∑ i, (y i)^2 ≤ (∑ i, |y i|)^2 := by
  simp only [← sq_abs (y _)]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg (y i)

theorem square_sub_ge (x y : I → ℝ) :
    (∑ i, (x i)^2)/2 - ∑ i, (y i)^2 ≤ ∑ i, ((x-y) i)^2 := by
  rw [Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply]
  nlinarith [sq_nonneg (x i - 2 * y i)]

theorem bell_mul_exp_le (hs : 1 ≤ s) (x y : I → ℝ) :
    bell s (x-y) * Real.exp (∑ i, |x i|) ≤ Real.exp ((∑ i, (y i)^2)/2) * majorant x := by
  rw [majorant_eq,bell,mul_left_comm,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := square_sub_ge x y
  have hp : 0 ≤ ∑ i, ((x-y) i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) hp]

theorem integrable_bell_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : (I → ℝ) → E} (hc : Continuous Ψ) (hs : 1 ≤ s)
    (hb : ∀ x, ‖Ψ x‖ ≤ A * Real.exp (∑ i, |x i|)) (y : I → ℝ) :
    Integrable (fun x => bell s (x-y) • Ψ x) := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hb 0)
  refine (integrable_majorant.const_mul (A * Real.exp ((∑ i, (y i)^2)/2))).mono'
    (((continuous_bell s).comp (continuous_id.sub continuous_const)).smul hc).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul,Real.norm_of_nonneg (bell_pos _ _).le]
  refine (mul_le_mul_of_nonneg_left (hb x) (bell_pos _ _).le).trans ?_
  rw [mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (bell_mul_exp_le hs x y) hA

/-- The two weights inside and outside the box. -/
theorem bell_compare (hs : 1 ≤ s) (hr : 0 < r) (hy : ∑ i, |y i| ≤ r/8)
    (hb : ∀ x, |Φ x| ≤ A * Real.exp (∑ i, |x i|))
    (hp : ∀ x, (∀ i, |x i| ≤ r) → 0 ≤ Φ x) (x : I → ℝ) :
    bell s (x-y) * |Φ x| ≤ Real.exp (s * r^2/8) * (bell s x * Φ x) +
      2 * A * Real.exp (-(s * r^2/16)) * majorant x := by
  have hp' : 0 < s := zero_lt_one.trans_le hs
  have hA : 0 ≤ A := by simpa using (abs_nonneg _).trans (hb 0)
  by_cases hx : ∀ i, |x i| ≤ r
  · rw [abs_of_nonneg (hp x hx),← mul_assoc]
    refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ (hp x hx))
      (mul_nonneg (by positivity) (majorant_nonneg x))
    rw [bell,bell,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hi : ∑ i, x i * y i ≤ r * (r/8) := by
      refine le_trans (Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_)
        ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hy hr.le))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)
    have he : ∑ i, ((x-y) i)^2 = ∑ i, (x i)^2 - 2 * ∑ i, x i * y i + ∑ i, (y i)^2 := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
    have hq : 0 ≤ ∑ i, (y i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hi hp'.le,mul_nonneg hp'.le hq]
  · push Not at hx
    obtain ⟨i,hi⟩ := hx
    have hx2 : r^2 ≤ ∑ i, (x i)^2 := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => (x i)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      rw [← sq_abs (x i)]
      exact pow_le_pow_left₀ hr.le hi.le 2
    have hy2 : ∑ i, (y i)^2 ≤ r^2/64 := (square_le_sum y).trans
      ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hy 2).trans_eq (by ring))
    have hd := square_sub_ge x y
    set X := ∑ i, (x i)^2
    set D := ∑ i, ((x-y) i)^2
    let G := Real.exp (-(s * r^2/16)) * Real.exp (-X/8)
    have hG : G = Real.exp (-(s * r^2/16) + -X/8) := (Real.exp_add _ _).symm
    have h1 : bell s (x-y) ≤ G := by
      rw [bell,hG]
      apply Real.exp_le_exp.mpr
      change -(s/2) * D ≤ _
      nlinarith [mul_nonneg hp'.le (show 0 ≤ D - (X/4 + r^2/8) by linarith [sq_nonneg r]),
        mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ X by positivity)]
    have h2 : Real.exp (s * r^2/8) * bell s x ≤ G := by
      rw [bell,← Real.exp_add,hG]
      apply Real.exp_le_exp.mpr
      change _ + -(s/2) * X ≤ _
      nlinarith [mul_nonneg hp'.le (show 0 ≤ X - r^2 by linarith),
        mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ X by positivity)]
    have h3 : G * |Φ x| ≤ A * Real.exp (-(s * r^2/16)) * majorant x := by
      refine (mul_le_mul_of_nonneg_left (hb x) (by positivity)).trans_eq ?_
      rw [majorant_eq]
      ring
    have h4 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (Φ x))
    have h5 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (Φ x))
    have h6 := mul_le_mul_of_nonneg_left (neg_abs_le (Φ x))
      (mul_pos (Real.exp_pos (s * r^2/8)) (bell_pos s x)).le
    linarith

theorem tail_bound (hc : Continuous Φ) (hs : 1 ≤ s) (hr : 0 < r) (hy : ∑ i, |y i| ≤ r/8)
    (hb : ∀ x, |Φ x| ≤ A * Real.exp (∑ i, |x i|))
    (hp : ∀ x, (∀ i, |x i| ≤ r) → 0 ≤ Φ x) (hz : ∫ x, bell s x * Φ x = 0) :
    |∫ x, bell s (x-y) * Φ x| ≤
      2 * A * Real.exp (-(s * r^2/16)) * ∫ x : I → ℝ, majorant x := by
  have hi := integrable_bell_mul hc hs hb y
  have h0 := integrable_bell_mul hc hs hb 0
  simp only [smul_eq_mul,sub_zero] at hi h0
  refine abs_integral_le_integral_abs.trans ?_
  have hm := integral_mono hi.abs ((h0.const_mul (Real.exp (s * r^2/8))).add
    (integrable_majorant.const_mul (2 * A * Real.exp (-(s * r^2/16))))) (fun x => by
      simp only [Pi.add_apply,abs_mul,abs_of_pos (bell_pos _ _)]
      exact bell_compare hs hr hy hb hp x)
  refine hm.trans_eq ?_
  rw [integral_add' (h0.const_mul _) (integrable_majorant.const_mul _),integral_const_mul,
    integral_const_mul,hz,mul_zero,zero_add]

end Separation

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
