module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bound

/-! In a plane without a field the fourth power of the transverse pair is
bounded by the product of both coordinates at the two sites,
uniform-phase-diagram/arm/conditional.md, lines 43–50. Two units of charge
are compared with one by the fourth power bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory LeeYang PhaseDiagram Plane

theorem re_div (x y : Circle) : XY.re (x / y) = XY.re x * XY.re y + XY.im x * XY.im y := by
  simp only [XY.re, XY.im, div_eq_mul_inv, Circle.coe_mul,
    Circle.coe_inv_eq_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem im_mul_im (x y : Circle) :
    XY.im x * XY.im y = 1/2 * (XY.re (x / y) - XY.re (x * y)) := by
  rw [re_div, XY.real_mul]
  ring

theorem mixed_mul_mixed (x y : Circle) :
    XY.re x * XY.im x * (XY.re y * XY.im y) =
      1/8 * (XY.re (x^2 / y^2) - XY.re (x^2 * y^2)) := by
  have hi (z : Circle) : XY.im (z^2) = 2 * (XY.re z * XY.im z) := by
    simp only [XY.re, XY.im, sq, Circle.coe_mul, Complex.mul_im]
    ring
  rw [re_div, XY.real_mul, hi, hi]
  ring

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {σ : I → Spin N}

omit [Fintype I] in
theorem along_double (i k : I) : Along (fun x => 1/4 * XY.im (x i ^ 2 * x k ^ 2))
    (fun x => XY.re (x i ^ 2 * x k ^ 2)) := by
  intro t x
  have he (r : ℝ) : (rotate r x i)^2 * (rotate r x k)^2 =
      Circle.exp (4 * r) * (x i ^ 2 * x k ^ 2) := by
    have h4 : Circle.exp (4 * r) = Circle.exp r ^ 4 := by
      apply Circle.ext
      simp only [Circle.coe_exp, Circle.coe_pow, ← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [h4, rotate, rotate]
    simp only [mul_pow]
    rw [show (4:ℕ) = 2 + 2 from rfl, pow_add]
    exact mul_mul_mul_comm _ _ _ _
  simp only [he]
  have := ((hasDerivAt_im (4 * t) (x i ^ 2 * x k ^ 2)).scomp t
    ((hasDerivAt_id t).const_mul 4)).const_mul (1/4)
  refine this.congr_deriv ?_
  simp

theorem bracket_zero {F G : (I → Circle) → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hd : Along F G) : bracket a b u v J 0 σ G = 0 := by
  rw [bracket_along hF hG hd]
  simp

/-- The product of both plane coordinates at two sites, given all others. -/
def double (a b : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (σ : I → Spin N) (i j : I) : ℝ :=
  bracket a b u v J h σ (fun x => radius a b (σ i) * XY.re (x i) * (radius a b (σ i) * XY.im (x i)) *
    (radius a b (σ j) * XY.re (x j) * (radius a b (σ j) * XY.im (x j))))

theorem pair_pow_le (hJ : ∀ e, 0 ≤ J e) (σ : I → Spin N) (i j : I) :
    2 * pair a b u v J 0 σ i j ^ 4 ≤ double a b u v J 0 σ i j := by
  let r := radius a b (σ i)
  let s := radius a b (σ j)
  let q : XY.Charge I := XY.evaluation i / XY.evaluation j
  let A := coupling a b u v J 0 σ
  have hr : 0 ≤ r := radius_nonneg _
  have hs : 0 ≤ s := radius_nonneg _
  have hc (n : ℕ) : Continuous fun x : I → Circle => XY.re (x i ^ n / x j ^ n) :=
    XY.continuous_re.comp (((continuous_apply i).pow n).div' ((continuous_apply j).pow n))
  have hc' (n : ℕ) : Continuous fun x : I → Circle => XY.re (x i ^ n * x j ^ n) :=
    XY.continuous_re.comp (((continuous_apply i).pow n).mul ((continuous_apply j).pow n))
  have hci (n : ℕ) : Continuous fun x : I → Circle => XY.im (x i ^ n * x j ^ n) :=
    XY.continuous_im.comp (((continuous_apply i).pow n).mul ((continuous_apply j).pow n))
  have h1 : pair a b u v J 0 σ i j = r * s * (1/2 * XY.fourier (charge u v) A q) := by
    rw [pair]
    congr 1
    simp only [im_mul_im]
    rw [bracket_const_mul, bracket_sub (by simpa using hc 1) (by simpa using hc' 1),
      bracket_zero ((continuous_re i).mul (continuous_im j)) (by simpa using hc' 1)
        (along_mixed i j), sub_zero, ← bracket_character]
    rfl
  have h2 : double a b u v J 0 σ i j =
      r^2 * s^2 * (1/8 * XY.fourier (charge u v) A (q^2)) := by
    have he : (fun x : I → Circle => r * XY.re (x i) * (r * XY.im (x i)) *
        (s * XY.re (x j) * (s * XY.im (x j)))) =
          fun x => (r^2 * s^2 * (1/8)) * (XY.re (x i ^ 2 / x j ^ 2) - XY.re (x i ^ 2 * x j ^ 2)) := by
      funext x
      have := mixed_mul_mixed (x i) (x j)
      linear_combination (r^2 * s^2) * this
    rw [double]
    change bracket a b u v J 0 σ (fun x : I → Circle => r * XY.re (x i) * (r * XY.im (x i)) *
        (s * XY.re (x j) * (s * XY.im (x j)))) = _
    rw [he, bracket_const_mul, bracket_sub (hc 2) (hc' 2),
      bracket_zero (continuous_const.mul (hci 2)) (hc' 2) (along_double i j), sub_zero,
      ← bracket_character, mul_assoc]
    congr 3
    funext x
    change XY.re (x i ^ 2 / x j ^ 2) = XY.re ((x i / x j) ^ 2)
    rw [div_pow]
  have h3 : XY.fourier (charge u v) A q ^ 4 ≤ XY.fourier (charge u v) A (q^2) :=
    XY.fourier_power_le (charge u v) (coupling_nonneg u v hJ (fun _ => le_rfl) σ) q 2
  have h4 : r^4 * s^4 ≤ r^2 * s^2 := by
    have hr1 : r^2 ≤ 1 := pow_le_one₀ hr (radius_le_one _)
    have hs1 : s^2 ≤ 1 := pow_le_one₀ hs (radius_le_one _)
    have h5 := mul_le_mul hr1 hs1 (sq_nonneg s) zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ r^2 * s^2)]
  have h5 : 0 ≤ XY.fourier (charge u v) A q ^ 4 := by positivity
  rw [h1, h2]
  calc
    _ = r^4 * s^4 * (1/8 * XY.fourier (charge u v) A q ^ 4) := by ring
    _ ≤ r^2 * s^2 * (1/8 * XY.fourier (charge u v) A q ^ 4) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
