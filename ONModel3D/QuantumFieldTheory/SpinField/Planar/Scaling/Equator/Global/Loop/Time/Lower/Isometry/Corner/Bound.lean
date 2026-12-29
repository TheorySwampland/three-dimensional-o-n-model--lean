module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Corner.Branch
import Mathlib.Tactic

/-! The normalized corner map fits strictly inside at least one of the
two spatial margins at every point of the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

theorem boundary_eq {a b : ℝ} {ζ : ℂ} (ha : 0 < a) (hζ : ‖ζ‖ = 1) :
    distance a b ^ 2 * (P a b ζ).re ^ 2 = max (A a b 1 ζ) (B a b 1 ζ) := by
  have hd : (z a 1 ζ).re*(w b 1 ζ).re+(z a 1 ζ).im*(w b 1 ζ).im = 0 := by
    rw [dot,hζ]
    norm_num
  have hr : (base a b ζ).re = A a b 1 ζ + B a b 1 ζ := by
    simp only [base,A,B,pow_two,Complex.add_re,Complex.mul_re]
    ring
  have hn : ‖base a b ζ‖ = |A a b 1 ζ - B a b 1 ζ| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),sq_abs,norm_sq]
    have hsq : (base a b ζ).re^2+(base a b ζ).im^2 =
        (A a b 1 ζ-B a b 1 ζ)^2+
          4*((z a 1 ζ).re*(w b 1 ζ).re+(z a 1 ζ).im*(w b 1 ζ).im)^2 := by
      simp only [base,A,B,pow_two,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
      ring
    rw [hsq,hd,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
  have hs : ((Complex.sqrt (base a b ζ)).re)^2 = (‖base a b ζ‖+(base a b ζ).re)/2 := by
    rw [Complex.sqrt,Complex.cpow_inv_two_re,Real.sq_sqrt]
    have h := (abs_le.mp (Complex.abs_re_le_norm (base a b ζ))).1
    linarith only [h]
  have hscale : distance a b ^ 2 * (P a b ζ).re ^ 2 = ((Complex.sqrt (base a b ζ)).re)^2 := by
    rw [P,Complex.div_ofReal_re,div_pow]
    field_simp [(distance_pos ha).ne']
  rw [hscale,hs,hn,hr]
  rcases le_total (A a b 1 ζ) (B a b 1 ζ) with h | h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem scale {a b r : ℝ} {ζ : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hζ : ‖ζ‖ ≤ 1) :
    r^2 * A a b 1 ζ ≤ A a b r ζ ∧ r^2 * B a b 1 ζ ≤ B a b r ζ := by
  have hx := abs_le.mp ((Complex.abs_re_le_norm ζ).trans hζ)
  have hp0 : 0 ≤ r*(a*(1+ζ.re)) := mul_nonneg hr0 (mul_nonneg ha (by linarith only [hx.1]))
  have hq0 : 0 ≤ r*(b*(1-ζ.re)) := mul_nonneg hr0 (mul_nonneg hb (by linarith only [hx.2]))
  have hp : r*(a*(1+ζ.re)) ≤ a*(1+r*ζ.re) := by
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hr1)]
  have hq : r*(b*(1-ζ.re)) ≤ b*(1-r*ζ.re) := by
    nlinarith only [mul_nonneg hb (sub_nonneg.mpr hr1)]
  have hp₂ := (sq_le_sq₀ hp0 (hp0.trans hp)).2 hp
  have hq₂ := (sq_le_sq₀ hq0 (hq0.trans hq)).2 hq
  constructor
  · simp only [A,z_re,w_im,one_mul]
    nlinarith only [hp₂]
  · simp only [B,w_re,z_im,one_mul]
    nlinarith only [hq₂]

theorem boundary_lt {a b d r : ℝ} {ζ : ℂ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hr : d / distance a b < r) (hr1 : r < 1) (hζ : ‖ζ‖ = 1) :
    d^2*(P a b ζ).re^2 < max (A a b r ζ) (B a b r ζ) := by
  have hD := distance_pos (b := b) ha
  have hr0 : 0 < r := (div_pos hd hD).trans hr
  have hmul := (div_lt_iff₀ hD).mp hr
  have hpow : d^2 < (r*distance a b)^2 := (sq_lt_sq₀ hd.le (mul_pos hr0 hD).le).2 hmul
  by_cases hP : (P a b ζ).re = 0
  · simpa only [hP,zero_pow (by decide : 2 ≠ 0),mul_zero] using
      (interior_pos ha hb hr0.le hr1 hζ.le).2.2
  have hs := scale ha.le hb.le hr0.le hr1.le hζ.le
  have hmax : r^2 * max (A a b 1 ζ) (B a b 1 ζ) ≤ max (A a b r ζ) (B a b r ζ) := by
    rcases le_total (A a b 1 ζ) (B a b 1 ζ) with h | h
    · rw [max_eq_right h]
      exact hs.2.trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact hs.1.trans (le_max_left _ _)
  calc
    _ < (r*distance a b)^2*(P a b ζ).re^2 :=
      mul_lt_mul_of_pos_right hpow (sq_pos_of_ne_zero hP)
    _ = r^2 * max (A a b 1 ζ) (B a b 1 ζ) := by
      rw [mul_pow,mul_assoc,boundary_eq ha hζ]
    _ ≤ _ := hmax

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
