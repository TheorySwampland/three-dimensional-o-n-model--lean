module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Gaussian
import Mathlib.Tactic.Positivity

/-! Uniform bounds for a smoothed wave and its first two directional
derivatives, uniform-phase-diagram/center/smooth.md, (2), and
center/pressure.md, lines 16–32. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory ProbabilityTheory

namespace Wave

variable {κ : Type*} [Fintype κ] (w : Wave κ)

theorem angle_shift (s z u : κ → ℝ) (m : w.Index) :
    w.angle m (fun k => u k + s k * z k) = w.angle m u + ∑ k, s k * w.freq m k * z k := by
  have h : ∑ k, s k * w.freq m k * z k = ∑ k, w.freq m k * (s k * z k) :=
    Finset.sum_congr rfl fun _ _ => by ring
  simp only [angle, mul_add, Finset.sum_add_distrib]
  rw [add_right_comm, h]

theorem cos_eq (x y : ℝ) : Real.cos (x + y) =
    (Complex.exp (x * Complex.I) * Complex.exp (y * Complex.I)).re := by
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]

theorem integrable_phase (a : κ → ℝ) :
    Integrable (fun z : κ → ℝ => Complex.exp ((∑ k, a k * z k : ℝ) * Complex.I)) (noise κ) := by
  refine (integrable_const (1:ℝ)).mono' ?_ (.of_forall fun z => ?_)
  · have h : Continuous fun z : κ → ℝ => Complex.exp ((∑ k, a k * z k : ℝ) * Complex.I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))).mul
          continuous_const)
    exact h.aestronglyMeasurable
  · rw [Complex.norm_exp_ofReal_mul_I]

theorem integral_cos (x : ℝ) (a : κ → ℝ) :
    ∫ z : κ → ℝ, Real.cos (x + ∑ k, a k * z k) ∂noise κ =
      Real.exp (-(∑ k, a k ^ 2) / 2) * Real.cos x := by
  simp only [cos_eq]
  have h := integral_re ((integrable_phase a).const_mul (Complex.exp (x * Complex.I)))
  simp only [RCLike.re_eq_complex_re] at h
  rw [h, integral_const_mul, integral_phase, ← Complex.ofReal_exp, mul_comm,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem integrable_coord_cos (x : ℝ) (a : κ → ℝ) (l : κ) :
    Integrable (fun z : κ → ℝ => z l * Real.cos (x + ∑ k, a k * z k)) (noise κ) := by
  refine (integrable_coord l).abs.mono' ?_ (.of_forall fun z => ?_)
  · have : Continuous fun z : κ → ℝ => z l * Real.cos (x + ∑ k, a k * z k) := by fun_prop
    exact this.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem integral_coord_cos (x : ℝ) (a : κ → ℝ) (l : κ) :
    ∫ z : κ → ℝ, z l * Real.cos (x + ∑ k, a k * z k) ∂noise κ =
      -(a l * Real.exp (-(∑ k, a k ^ 2) / 2) * Real.sin x) := by
  have hi : Integrable (fun z : κ → ℝ => (z l : ℂ) *
      Complex.exp ((∑ k, a k * z k : ℝ) * Complex.I)) (noise κ) := by
    refine (integrable_coord l).abs.mono' ?_ (.of_forall fun z => ?_)
    · fun_prop
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h := integral_re (hi.const_mul (Complex.exp (x * Complex.I)))
  simp only [RCLike.re_eq_complex_re] at h
  have he (z : κ → ℝ) : z l * Real.cos (x + ∑ k, a k * z k) = (Complex.exp (x * Complex.I) *
      ((z l : ℂ) * Complex.exp ((∑ k, a k * z k : ℝ) * Complex.I))).re := by
    rw [mul_left_comm, Complex.re_ofReal_mul, cos_eq]
  simp only [he]
  rw [h, integral_const_mul, integral_coord_phase, ← Complex.ofReal_exp]
  have e : Complex.exp (x * Complex.I) * (a l * Complex.I *
      (Real.exp (-(∑ k, a k ^ 2) / 2) : ℂ)) =
      ((a l * Real.exp (-(∑ k, a k ^ 2) / 2) : ℝ) : ℂ) *
        (Complex.exp (x * Complex.I) * Complex.I) := by
    push_cast
    ring
  rw [e, Complex.re_ofReal_mul, Complex.mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- The smoothed wave is a Gaussian average of the wave. -/
theorem integral_value (s u : κ → ℝ) :
    ∫ z, w.value (fun k => u k + s k * z k) ∂noise κ = (w.smooth s).value u := by
  have hi (m : w.Index) : Integrable (fun z : κ → ℝ => w.coeff m *
      Real.cos (w.angle m u + ∑ k, s k * w.freq m k * z k)) (noise κ) := by
    refine Integrable.const_mul ((integrable_const (1:ℝ)).mono' ?_ (.of_forall fun z => ?_)) _
    · have : Continuous fun z : κ → ℝ =>
        Real.cos (w.angle m u + ∑ k, s k * w.freq m k * z k) := by fun_prop
      exact this.aestronglyMeasurable
    · exact Real.abs_cos_le_one _
  simp only [value, angle_shift]
  rw [integral_finsetSum _ fun m _ => hi m]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_cos]
  simp only [smooth, spread, angle]
  ring

theorem integrable_linear_value (d s u : κ → ℝ) :
    Integrable (fun z => (∑ k, d k * z k) * w.value (fun k => u k + s k * z k)) (noise κ) := by
  refine ((integrable_linear d).abs.mul_const w.mass).mono' ?_ (.of_forall fun z => ?_)
  · have h1 : Continuous fun z : κ → ℝ => ∑ k, d k * z k := by fun_prop
    have h2 : Continuous fun z : κ → ℝ => w.value (fun k => u k + s k * z k) :=
      w.continuous_value.comp (by fun_prop)
    exact (h1.mul h2).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (w.abs_value_le _) (abs_nonneg _)

/-- A linear form in the noise gives one derivative of the smoothed wave. -/
theorem integral_linear_value (d s u : κ → ℝ) :
    ∫ z, (∑ k, d k * z k) * w.value (fun k => u k + s k * z k) ∂noise κ =
      ∑ k, d k * s k * ((w.smooth s).slope k).value u := by
  have hi (k : κ) (m : w.Index) : Integrable (fun z : κ → ℝ => d k * w.coeff m *
      (z k * Real.cos (w.angle m u + ∑ l, s l * w.freq m l * z l))) (noise κ) :=
    (integrable_coord_cos _ _ k).const_mul _
  have he (z : κ → ℝ) : (∑ k, d k * z k) * w.value (fun k => u k + s k * z k) =
      ∑ k, ∑ m, d k * w.coeff m *
        (z k * Real.cos (w.angle m u + ∑ l, s l * w.freq m l * z l)) := by
    simp only [value, angle_shift, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [he]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun m _ => hi k m]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun m _ => hi k m, slope_value, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_coord_cos]
  simp only [smooth, spread, angle]
  ring

variable {w} {A : ℝ}

theorem abs_smooth_le (hA : ∀ u, |w.value u| ≤ A) (s u : κ → ℝ) :
    |(w.smooth s).value u| ≤ A := by
  rw [← integral_value]
  have h := norm_integral_le_of_norm_le_const (μ := noise κ)
    (f := fun z => w.value (fun k => u k + s k * z k)) (C := A) (.of_forall fun z => hA _)
  simpa using h

/-- The directional derivative of a smoothed wave. -/
theorem abs_slope_le (hA : ∀ u, |w.value u| ≤ A) {r : ℝ} (hr : 0 < r) (d u : κ → ℝ) :
    |∑ k, d k * ((w.smooth fun _ => r).slope k).value u| ≤ A / r * Real.sqrt (∑ k, d k ^ 2) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA u)
  let D := Real.sqrt (∑ k, d k ^ 2)
  have hD : D^2 = ∑ k, d k ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  obtain ⟨hi, hv⟩ := integral_linear_sq d
  have h := w.integral_linear_value d (fun _ => r) u
  have hL : |∫ z, (∑ k, d k * z k) * w.value (fun k => u k + r * z k) ∂noise κ| ≤ A * D := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hlin := integrable_linear (κ := κ) d
    have h1 : |∫ z, (∑ k, d k * z k) * w.value (fun k => u k + r * z k) ∂noise κ| ≤
        ∫ z, A * |∑ k, d k * z k| ∂noise κ := by
      refine (abs_integral_le_integral_abs).trans (integral_mono
        (w.integrable_linear_value d (fun _ => r) u).abs (hlin.abs.const_mul A) fun z => ?_)
      change |(∑ k, d k * z k) * w.value (fun k => u k + r * z k)| ≤ A * |∑ k, d k * z k|
      rw [abs_mul, mul_comm A]
      exact mul_le_mul_of_nonneg_left (hA _) (abs_nonneg _)
    have h2 : ∫ z, |∑ k, d k * z k| ∂noise κ ≤ D := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hp : 0 < D + ε := add_pos_of_nonneg_of_pos hD0 hε
      have h3 : ∫ z, |∑ k, d k * z k| ∂noise κ ≤
          ∫ z, ((∑ k, d k * z k)^2 / (2 * (D + ε)) + (D + ε) / 2) ∂noise κ := by
        refine integral_mono hlin.abs ((hi.div_const _).add (integrable_const _)) fun z => ?_
        change |∑ k, d k * z k| ≤ (∑ k, d k * z k)^2 / (2 * (D + ε)) + (D + ε) / 2
        rw [← sq_abs, div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
        linarith only [sq_nonneg (|∑ k, d k * z k| - (D + ε))]
      rw [integral_add (hi.div_const _) (integrable_const _), integral_div, hv, ← hD] at h3
      simp only [integral_const, probReal_univ, one_smul] at h3
      have h4 : D^2 / (2 * (D + ε)) ≤ (D + ε) / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        have := pow_le_pow_left₀ hD0 (le_add_of_nonneg_right hε.le : D ≤ D + ε) 2
        linarith only [this]
      linarith only [h3, h4]
    rw [integral_const_mul] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hA0).trans (le_add_of_nonneg_right hδ.le))
  have he : ∑ k, d k * r * ((w.smooth fun _ => r).slope k).value u =
      r * ∑ k, d k * ((w.smooth fun _ => r).slope k).value u := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h, he, abs_mul, abs_of_pos hr] at hL
  rw [div_mul_eq_mul_div, le_div_iff₀ hr, mul_comm]
  exact hL

variable (w) in
/-- The derivative in a fixed direction, as one wave. -/
def along (d : κ → ℝ) : Wave κ :=
  { w with coeff := fun m => w.coeff m * ∑ k, d k * w.freq m k
           phase := fun m => w.phase m + Real.pi / 2 }

theorem along_value (d u : κ → ℝ) :
    (w.along d).value u = ∑ k, d k * (w.slope k).value u := by
  have h : (w.along d).value u =
      -∑ m, w.coeff m * (∑ k, d k * w.freq m k) * Real.sin (w.angle m u) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have ha : (w.along d).angle m u = w.angle m u + Real.pi / 2 := by
      simp only [along, angle, add_assoc]
    rw [ha, Real.cos_add_pi_div_two, mul_neg]
    rfl
  simp only [h, slope_value, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem smooth_congr {v : Wave κ} (h : ∀ u, w.value u = v.value u) (s u : κ → ℝ) :
    (w.smooth s).value u = (v.smooth s).value u := by
  simp only [← integral_value, h]

theorem slope_congr {v : Wave κ} (h : ∀ u, w.value u = v.value u) (k : κ) (u : κ → ℝ) :
    (w.slope k).value u = (v.slope k).value u := by
  classical
  have h1 := w.hasDerivAt_value k u (u k)
  have h2 := v.hasDerivAt_value k u (u k)
  simp only [← h] at h2
  simpa only [Function.update_eq_self] using h1.unique h2

theorem smooth_along (s d u : κ → ℝ) :
    ((w.smooth s).along d).value u = ((w.along d).smooth s).value u := by
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [smooth, along, spread, angle]
  ring

/-- The second directional derivative of a smoothed wave. -/
theorem abs_slope_slope_le (hA : ∀ u, |w.value u| ≤ A) {r : ℝ} (hr : 0 < r) (d u : κ → ℝ) :
    |∑ l, d l * ∑ k, d k * (((w.smooth fun _ => r).slope k).slope l).value u| ≤
      2 * A / r^2 * ∑ k, d k ^ 2 := by
  let q := r / Real.sqrt 2
  have h2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hq : 0 < q := div_pos hr h2
  have hq2 : q^2 = r^2 / 2 := by rw [div_pow, Real.sq_sqrt two_pos.le]
  let D := Real.sqrt (∑ k, d k ^ 2)
  have hD : D^2 = ∑ k, d k ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let v := (w.smooth fun _ => q).along d
  have hv (u : κ → ℝ) : |v.value u| ≤ A / q * D := by
    rw [along_value]
    exact abs_slope_le hA hq d u
  have he (u : κ → ℝ) : ((w.smooth fun _ => r).along d).value u =
      (v.smooth fun _ => q).value u := by
    rw [smooth_along, ← smooth_smooth (s := fun _ => q) (s' := fun _ => q) (r := fun _ => r)
      (w.along d) (fun _ => by linarith only [hq2])]
    exact smooth_congr (fun u => (smooth_along _ _ u).symm) _ _
  have hs (l : κ) : ∑ k, d k * (((w.smooth fun _ => r).slope k).slope l).value u =
      ((v.smooth fun _ => q).slope l).value u := by
    rw [← slope_congr he l u]
    classical
    have h1 := ((w.smooth fun _ => r).along d).hasDerivAt_value l u (u l)
    have h3 : HasDerivAt (fun y => ∑ k, d k * ((w.smooth fun _ => r).slope k).value
        (Function.update u l y)) (∑ k, d k * (((w.smooth fun _ => r).slope k).slope l).value
          (Function.update u l (u l))) (u l) :=
      HasDerivAt.fun_sum fun k _ => (((w.smooth fun _ => r).slope k).hasDerivAt_value l u
        (u l)).const_mul (d k)
    simp only [← along_value] at h3
    simpa only [Function.update_eq_self] using h3.unique h1
  simp only [hs]
  refine (abs_slope_le hv hq d u).trans_eq ?_
  change A / q * D / q * D = _
  rw [← hD]
  have hq0 := hq.ne'
  have hr0 := hr.ne'
  calc A / q * D / q * D = A * D^2 / q^2 := by field_simp
    _ = 2 * A / r^2 * D^2 := by rw [hq2]; field_simp

end Wave

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
