module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row.Angle
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Interlacing of the real roots at one site, positive/orbit.md (1) and
reconnect/relation.md (2). The polynomials in the source of the outer window are a power
of the variable times a linear or a quadratic polynomial in its square. If a pair has no
common zero in the two upper half planes, the coefficients satisfy one inequality without
division by the constant or the linear term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open Polynomial
open Graph.Row (Stable)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole

/-- The quadratic polynomial `U - 4 X s + M s ^ 2` in `s = t ^ 2`, times `t ^ k`. -/
def quad (k : ℕ) (U T M : ℝ) : ℝ[X] := X ^ k * (C U - C (4 * T) * X ^ 2 + C M * X ^ 4)

/-- The linear polynomial `V - M s` in `s = t ^ 2`, times `2 t ^ k`. -/
def line (k : ℕ) (V M : ℝ) : ℝ[X] := C 2 * X ^ k * (C V - C M * X ^ 2)

variable {M N : ℝ[X]} {k : ℕ} {U T Q V L U' T' Q' : ℝ}

/-- The value of `N` at a real zero of `M` is a nonnegative multiple of the derivative. -/
theorem contact (h : Stable M N) (hM : M ≠ 0) {a : ℝ} (ha : M.eval a = 0) :
    ∃ d, 0 ≤ d ∧ (X - C a) ^ M.rootMultiplicity a ∣ N - C d * blade M a ∧
      N.eval a = d * M.derivative.eval a := by
  obtain ⟨d, hd, hl⟩ := h.local hM a
  refine ⟨d, hd, hl, ?_⟩
  have hb : (X - C a) * blade M a = M := mul_blade ha
  have hz : M.derivative.eval a = (blade M a).eval a := by
    conv_lhs => rw [← hb]
    simp [derivative_mul]
  have h1 : (X - C a) ∣ N - C d * blade M a :=
    (dvd_pow_self _ ((rootMultiplicity_pos hM).mpr ha).ne').trans hl
  have h2 := dvd_iff_isRoot.mp h1
  rw [IsRoot.def, eval_sub, eval_mul, eval_C] at h2
  rw [hz]
  linarith

theorem quad_ne_zero (hQ : 0 < Q) : quad k U T Q ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ X_ne_zero) fun h => ?_
  have := congrArg (fun p : ℝ[X] => p.coeff 4) h
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_zero] at this
  norm_num at this
  exact hQ.ne' this

/-- All complex zeros of the quadratic polynomial are real and nonnegative. -/
theorem quad_real (h : ∀ t : ℂ, 0 < t.im → aeval t (quad k U T Q) ≠ 0) {s : ℂ}
    (hs : (U : ℂ) - 4 * T * s + Q * s ^ 2 = 0) : s.im = 0 ∧ 0 ≤ s.re := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq s (n := 2) two_pos
  have hz (t : ℂ) (ht : t ^ 2 = s) : t.im ≤ 0 := by
    by_contra hi
    refine h t (not_le.mp hi) ?_
    simp only [quad, map_mul, map_pow, map_add, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap]
    rw [show t ^ 4 = s ^ 2 by rw [← ht]; ring, ht]
    push_cast
    rw [hs, mul_zero]
  have h1 := hz t ht
  have h2 := hz (-t) (by rw [neg_sq, ht])
  rw [Complex.neg_im] at h2
  have h3 : t.im = 0 := by linarith
  have h4 : t = (t.re : ℂ) := Complex.ext rfl (by simpa using h3)
  rw [← ht, h4, ← Complex.ofReal_pow]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩

/-- The signs of the coefficients and of the discriminant. -/
theorem quad_sign (hQ : 0 < Q) (h : ∀ t : ℂ, 0 < t.im → aeval t (quad k U T Q) ≠ 0) :
    0 ≤ T ∧ Q * U ≤ 4 * T ^ 2 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((4 * T ^ 2 - Q * U : ℝ) : ℂ) (n := 2) two_pos
  have hQ' : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  have hr (w : ℂ) (hw : w ^ 2 = ((4 * T ^ 2 - Q * U : ℝ) : ℂ)) :
      ((2 * T + w) / Q).im = 0 ∧ 0 ≤ ((2 * T + w) / Q).re := by
    refine quad_real h ?_
    push_cast at hw
    field_simp
    linear_combination hw
  obtain ⟨h1, h2⟩ := hr w hw
  obtain ⟨-, h3⟩ := hr (-w) (by rw [neg_sq, hw])
  rw [Complex.div_ofReal_re, le_div_iff₀ hQ, zero_mul] at h2 h3
  rw [Complex.div_ofReal_im, div_eq_zero_iff, or_iff_left hQ.ne'] at h1
  simp at h1 h2 h3
  refine ⟨by linarith, ?_⟩
  have h4 : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h1)
  rw [h4, ← Complex.ofReal_pow, Complex.ofReal_inj] at hw
  nlinarith [sq_nonneg w.re]

/-- The interlacing of the first and the second label at one site, positive/orbit.md (1). -/
theorem line_quad (h : Stable (line (k + 1) V L) (quad k U T Q)) (hV : 0 ≤ V) (hL : 0 < L)
    (hU : 0 ≤ U) (hT : 0 ≤ T) : V * Q ≤ 4 * T * L := by
  rcases hV.eq_or_lt with rfl | hV
  · rw [zero_mul]
    positivity
  let r := √(V / L)
  have hs : r ^ 2 = V / L := Real.sq_sqrt (div_nonneg hV.le hL.le)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hV hL)
  have hs' : L * r ^ 2 = V := by rw [hs, mul_div_cancel₀ _ hL.ne']
  have hM : line (k + 1) V L ≠ 0 := by
    intro h0
    have := congrArg (fun p : ℝ[X] => p.eval (2 * r)) h0
    simp only [line, eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_zero] at this
    have h1 : V - L * (2 * r) ^ 2 = -(3 * V) := by linear_combination -4 * hs'
    rw [h1] at this
    have h2 : 0 < 2 * (2 * r) ^ (k + 1) * (3 * V) := by positivity
    linarith
  obtain ⟨d, hd, -, he⟩ := contact h hM (a := r) (by
    simp only [line, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
    rw [hs', sub_self, mul_zero])
  have h1 : (line (k + 1) V L).derivative.eval r = -(4 * L * r ^ (k + 2)) := by
    simp only [line, derivative_mul, derivative_sub, derivative_C, derivative_X_pow, eval_add,
      eval_mul, eval_sub, eval_neg, eval_pow, eval_X, eval_C, zero_mul, zero_sub, zero_add,
      map_natCast, eval_natCast]
    push_cast
    linear_combination -(2 * (k + 1) * r ^ k) * hs'
  have h2 : (quad k U T Q).eval r = r ^ k * (U - 4 * T * r ^ 2 + Q * r ^ 4) := by
    simp [quad]
  rw [h1, h2] at he
  have h3 : U - 4 * T * r ^ 2 + Q * r ^ 4 ≤ 0 := by
    by_contra hn
    have h4 := mul_pos (pow_pos hr k) (not_le.mp hn)
    have h5 : 0 ≤ d * (4 * L * r ^ (k + 2)) := by positivity
    linarith
  have h6 : r ^ 2 * (Q * r ^ 2) ≤ r ^ 2 * (4 * T) := by nlinarith
  have h7 := le_of_mul_le_mul_left h6 (pow_pos hr 2)
  calc V * Q = L * (Q * r ^ 2) := by rw [← hs']; ring
    _ ≤ L * (4 * T) := mul_le_mul_of_nonneg_left h7 hL.le
    _ = _ := by ring

/-- The interlacing of two consecutive numbers of arms, reconnect/relation.md (2). -/
theorem quad_quad (h : Stable (quad k U T Q) (-quad (k + 1) U' T' Q'))
    (h0 : ∀ t : ℂ, 0 < t.im → aeval t (quad k U T Q) ≠ 0) (hQ : 0 < Q) (hU : 0 ≤ U)
    (hT' : 0 ≤ T') (hQ' : 0 ≤ Q') : U' * Q ≤ 16 * T' * T := by
  obtain ⟨hT, hd⟩ := quad_sign hQ h0
  let w := √(4 * T ^ 2 - Q * U)
  have hw : w ^ 2 = 4 * T ^ 2 - Q * U := Real.sq_sqrt (sub_nonneg.mpr hd)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw1 : w ≤ 2 * T := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg hQ.le hU]⟩
  rcases hT.eq_or_lt with rfl | hT
  · have hU0 : U = 0 := by nlinarith
    subst hU0
    have he : quad k 0 0 Q = C Q * X ^ (k + 4) := by simp [quad]; ring
    have hM : quad k 0 0 Q ≠ 0 := quad_ne_zero hQ
    obtain ⟨d, -, hl, -⟩ := contact h hM (a := 0) (by simp [quad])
    have hb : blade (quad k 0 0 Q) 0 = C Q * X ^ (k + 3) := by
      apply mul_left_cancel₀ (X_sub_C_ne_zero (0 : ℝ))
      rw [mul_blade (by simp [quad]), he, C_0, sub_zero]
      ring
    have hm : (quad k 0 0 Q).rootMultiplicity 0 = k + 4 := by
      rw [he, rootMultiplicity_C_mul hQ.ne']
      simpa using rootMultiplicity_X_sub_C_pow (0 : ℝ) (k + 4)
    rw [hm, hb, C_0, sub_zero] at hl
    have hc := X_pow_dvd_iff.mp hl (k + 1) (by omega)
    have h1 : (C d * (C Q * X ^ (k + 3)) : ℝ[X]).coeff (k + 1) = 0 := by
      rw [coeff_C_mul, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero, mul_zero]
    have h2 : (quad (k + 1) U' T' Q').coeff (k + 1) = U' := by
      rw [quad, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
      simp
    rw [coeff_sub, h1, coeff_neg, h2, sub_zero, neg_eq_zero] at hc
    simp [hc]
  let s := (2 * T + w) / Q
  have hs0 : 0 < s := by positivity
  let r := √s
  have hr : 0 < r := Real.sqrt_pos.mpr hs0
  have hs : r ^ 2 = s := Real.sq_sqrt hs0.le
  have hQs : Q * r ^ 2 = 2 * T + w := by rw [hs, mul_div_cancel₀ _ hQ.ne']
  have hq : U - 4 * T * r ^ 2 + Q * r ^ 4 = 0 := by
    apply mul_left_cancel₀ hQ.ne'
    linear_combination hw + (Q * r ^ 2 + w - 2 * T) * hQs
  obtain ⟨d, hd0, -, he⟩ := contact h (quad_ne_zero hQ) (a := r) (by
    simp only [quad, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C]
    rw [hq, mul_zero])
  have h1 : (quad k U T Q).derivative.eval r = 4 * r ^ (k + 1) * w := by
    simp only [quad, derivative_mul, derivative_add, derivative_sub, derivative_C,
      derivative_X_pow, eval_add, eval_mul, eval_sub, eval_neg, eval_pow, eval_X, eval_C,
      zero_mul, zero_sub, zero_add, map_natCast, eval_natCast]
    push_cast
    linear_combination (k * r ^ (k - 1)) * hq + 4 * r ^ (k + 1) * hQs
  have h2 : (-quad (k + 1) U' T' Q').eval r =
      -(r ^ (k + 1) * (U' - 4 * T' * r ^ 2 + Q' * r ^ 4)) := by simp [quad]
  rw [h1, h2] at he
  have h3 : U' - 4 * T' * r ^ 2 + Q' * r ^ 4 ≤ 0 := by
    by_contra hn
    have h4 := mul_pos (pow_pos hr (k + 1)) (not_le.mp hn)
    have h5 : 0 ≤ d * (4 * r ^ (k + 1) * w) := by positivity
    linarith
  have h6 : U' ≤ 4 * T' * r ^ 2 := by nlinarith [mul_nonneg hQ' (pow_pos hr 4).le]
  calc U' * Q ≤ 4 * T' * r ^ 2 * Q := mul_le_mul_of_nonneg_right h6 hQ.le
    _ = 4 * T' * (2 * T + w) := by rw [← hQs]; ring
    _ ≤ 4 * T' * (4 * T) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
