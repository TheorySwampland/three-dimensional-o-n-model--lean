module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Undirected
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Circle
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The even moments of the two coordinates of a uniform angle. The integral of a
derivative along the rotation vanishes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram

/-- The integral over the angle of the derivative along the rotation. -/
theorem integral_rotation_zero {f g : Circle → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ (z : Circle) (t : ℝ), HasDerivAt (fun t => f (Circle.exp t * z)) (g (Circle.exp t * z)) t) :
    ∫ z, g z ∂XY.uniform = 0 := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hr (t : ℝ) : Continuous fun z : Circle => Circle.exp t * z := continuous_const.mul continuous_id
  have hi {k : Circle → ℝ} (hk : Continuous k) : Integrable k XY.uniform :=
    hk.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := XY.uniform)
    (F := fun t z => f (Circle.exp t * z)) (F' := fun t z => g (Circle.exp t * z)) (x₀ := 0)
    (bound := fun _ => C) Filter.univ_mem (.of_forall fun t => (hf.comp (hr t)).aestronglyMeasurable)
    (hi (hf.comp (hr 0))) (hg.comp (hr 0)).aestronglyMeasurable
    (.of_forall fun z t _ => hC _ (Set.mem_univ _)) (integrable_const _)
    (.of_forall fun z t _ => h z t)).2
  have hc : (fun t => ∫ z, f (Circle.exp t * z) ∂XY.uniform) = fun _ => ∫ z, f z ∂XY.uniform :=
    funext fun t => integral_mul_left_eq_self f (Circle.exp t)
  rw [hc] at hd
  have he := hd.unique (hasDerivAt_const (0:ℝ) _)
  simpa using he

theorem hasDerivAt_re (z : Circle) (t : ℝ) :
    HasDerivAt (fun t => XY.re (Circle.exp t * z)) (-XY.im (Circle.exp t * z)) t := by
  have he (t : ℝ) : XY.re (Circle.exp t * z) = Real.cos t * XY.re z - Real.sin t * XY.im z := by
    simp [XY.re, XY.im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hi : XY.im (Circle.exp t * z) = Real.cos t * XY.im z + Real.sin t * XY.re z := by
    simp [XY.re, XY.im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp only [he, hi]
  exact (((Real.hasDerivAt_cos t).mul_const _).sub ((Real.hasDerivAt_sin t).mul_const _)).congr_deriv
    (by ring)

theorem hasDerivAt_im (z : Circle) (t : ℝ) :
    HasDerivAt (fun t => XY.im (Circle.exp t * z)) (XY.re (Circle.exp t * z)) t := by
  have he (t : ℝ) : XY.im (Circle.exp t * z) = Real.cos t * XY.im z + Real.sin t * XY.re z := by
    simp [XY.re, XY.im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hi : XY.re (Circle.exp t * z) = Real.cos t * XY.re z - Real.sin t * XY.im z := by
    simp [XY.re, XY.im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp only [he, hi]
  exact (((Real.hasDerivAt_cos t).mul_const _).add ((Real.hasDerivAt_sin t).mul_const _)).congr_deriv
    (by ring)

/-- The moments of the squares of the two coordinates of an angle. -/
def angleMoment (k l : ℕ) : ℝ := ∫ z, (XY.re z ^ 2) ^ k * (XY.im z ^ 2) ^ l ∂XY.uniform

theorem continuous_angle_square (k l : ℕ) :
    Continuous fun z : Circle => (XY.re z ^ 2) ^ k * (XY.im z ^ 2) ^ l :=
  ((XY.continuous_re.pow 2).pow k).mul ((XY.continuous_im.pow 2).pow l)

theorem angleMoment_parts (k l : ℕ) :
    ((l : ℝ) + 1/2) * angleMoment (k + 1) l = ((k : ℝ) + 1/2) * angleMoment k (l + 1) := by
  have hi {k : Circle → ℝ} (hk : Continuous k) : Integrable k XY.uniform :=
    hk.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := integral_rotation_zero (f := fun z => XY.re z ^ (2 * k + 1) * XY.im z ^ (2 * l + 1))
    (g := fun z => ((2 * l + 1 : ℕ) : ℝ) * ((XY.re z ^ 2) ^ (k + 1) * (XY.im z ^ 2) ^ l) -
      ((2 * k + 1 : ℕ) : ℝ) * ((XY.re z ^ 2) ^ k * (XY.im z ^ 2) ^ (l + 1)))
    ((XY.continuous_re.pow _).mul (XY.continuous_im.pow _))
    ((continuous_const.mul (continuous_angle_square _ _)).sub
      (continuous_const.mul (continuous_angle_square _ _))) fun z t => by
        refine (((hasDerivAt_re z t).fun_pow (2 * k + 1)).mul
          ((hasDerivAt_im z t).fun_pow (2 * l + 1))).congr_deriv ?_
        simp only [Nat.add_sub_cancel]
        ring
  have hm (c : ℝ) (k l : ℕ) : Integrable
      (fun z => c * ((XY.re z ^ 2) ^ k * (XY.im z ^ 2) ^ l)) XY.uniform :=
    hi (continuous_const.mul (continuous_angle_square k l))
  rw [integral_sub (hm _ _ _) (hm _ _ _), integral_const_mul, integral_const_mul] at h
  push_cast at h
  unfold angleMoment
  linarith

theorem angleMoment_add (k l : ℕ) :
    angleMoment (k + 1) l + angleMoment k (l + 1) = angleMoment k l := by
  have hi {k : Circle → ℝ} (hk : Continuous k) : Integrable k XY.uniform :=
    hk.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [angleMoment, angleMoment, ← integral_add (hi (continuous_angle_square _ _))
    (hi (continuous_angle_square _ _))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hz : XY.re z ^ 2 + XY.im z ^ 2 = 1 := by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    simpa only [XY.re, XY.im, sq] using h
  calc
    _ = (XY.re z ^ 2) ^ k * (XY.im z ^ 2) ^ l * (XY.re z ^ 2 + XY.im z ^ 2) := by ring
    _ = _ := by rw [hz, mul_one]

theorem angleMoment_nonneg (k l : ℕ) : 0 ≤ angleMoment k l :=
  integral_nonneg fun z => by positivity

theorem angleMoment_succ (k l : ℕ) :
    angleMoment (k + 1) l * ((k + l : ℕ) + 1 : ℝ) = ((k : ℝ) + 1/2) * angleMoment k l ∧
      angleMoment k (l + 1) * ((k + l : ℕ) + 1 : ℝ) = ((l : ℝ) + 1/2) * angleMoment k l := by
  have h1 := angleMoment_parts k l
  have h2 := angleMoment_add k l
  push_cast
  constructor
  · linear_combination h1 + ((k : ℝ) + 1/2) * h2
  · linear_combination -h1 + ((l : ℝ) + 1/2) * h2

theorem half_succ_ofReal (n : ℕ) : half (n + 1) = ENNReal.ofReal ((n : ℝ) + 1/2) * half n := by
  rw [half, ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num), ENNReal.ofReal_natCast, one_div,
    ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

/-- The even moments of an angle factor. -/
theorem angleMoment_eq (k l : ℕ) :
    ENNReal.ofReal (angleMoment k l) * ((k + l).factorial : ℝ≥0∞) = half k * half l := by
  have hf (n : ℕ) : ((n + 1).factorial : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 1) * n.factorial := by
    rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one, Nat.cast_add, Nat.cast_one]
  induction k generalizing l with
  | zero =>
    induction l with
    | zero => simp [angleMoment, half]
    | succ l ih =>
      have h := (angleMoment_succ 0 l).2
      rw [← add_assoc, hf, ← mul_assoc, ← ENNReal.ofReal_mul (angleMoment_nonneg _ _), h,
        ENNReal.ofReal_mul (by positivity), mul_assoc, ih, half_succ_ofReal l]
      ring
  | succ k ih =>
    have h := (angleMoment_succ k l).1
    rw [show k + 1 + l = k + l + 1 by omega, hf, ← mul_assoc,
      ← ENNReal.ofReal_mul (angleMoment_nonneg _ _), h,
      ENNReal.ofReal_mul (by positivity), mul_assoc, ih, half_succ_ofReal k]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
