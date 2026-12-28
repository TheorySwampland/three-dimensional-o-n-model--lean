module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Definition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The small energy expansion for a single transverse momentum -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone

open Real
variable {C R E p : ℝ}

private theorem cosh_bound (hE : 0 ≤ E) (he : E ≤ 1) :
    cosh E ≤ 1 + E^2/2 + E^4 * (5/96) := by
  have hn : ‖(E:ℂ) * Complex.I‖ = E := by simp [Real.norm_of_nonneg hE]
  have hc := Complex.cos_bound (hn.le.trans he)
  have ha : (1 - ((E:ℂ) * Complex.I)^2/2) = ((1 + E^2/2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [hn, Complex.cos_mul_I, ← Complex.ofReal_cosh, ha, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hc
  linarith only [le_of_abs_le hc]

private theorem cos_upper (x : ℝ) : cos x ≤ 1 - x^2/2 + x^4/24 := by
  have hs : |x| / 2 - (|x| / 2)^3 / 6 ≤ sin (|x| / 2) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    exact (sin_gt_sub_cube (half_pos (abs_pos.mpr hx))).le
  have ht := mul_le_mul_of_nonneg_left hs (abs_nonneg x)
  have hv := sq_nonneg (sin (|x|/2)-|x|/2)
  have hu := sin_sq_eq_half_sub (|x|/2)
  rw [show 2 * (|x|/2) = |x| by ring, cos_abs] at hu
  rw [← sq_abs x, show x^4 = |x|^4 by rw [show (4:ℕ) = 2*2 by decide,
    pow_mul, pow_mul, sq_abs]]
  linarith only [ht,hv,hu]

/-- A single-coordinate cosine bound is sufficient to control the boosted
momentum, with a quadratic relative error in the energy. -/
theorem speed (hE : 0 ≤ E) (he : E ≤ 1) (hp : |p| ≤ π)
    (h : 2 ≤ cosh E + cos p) : |p| ≤ (1 + 3*E^2) * E := by
  have h₁ := cosh_bound hE he
  have h₂ := cos_le_one_sub_mul_cos_sq hp
  have h₃ : (1:ℝ)/8 ≤ 2/π^2 := by
    rw [le_div_iff₀ (by positivity : 0 < π^2)]
    nlinarith [pi_pos, pi_lt_four]
  have ht : E^4 ≤ E^2 := pow_le_pow_of_le_one hE he (by decide)
  have hc : p^2 ≤ 8 * E^2 := by
    linarith only [h, h₁, h₂, ht, mul_le_mul_of_nonneg_right h₃ (sq_nonneg p),
      sq_nonneg E]
  have hq := pow_le_pow_left₀ (sq_nonneg p) hc 2
  have hd : p^2 ≤ E^2 + 6*E^4 := by
    linarith only [h, h₁, cos_upper p, hq, show 0 ≤ E^4 by positivity]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  linarith only [hd, show 0 ≤ E^6 by positivity]

theorem low (hR : 1 ≤ R) (hE : 0 ≤ E) (he : E ≤ R ^ (-(1/4:ℝ))) (hp : |p| ≤ π)
    (h : 2 ≤ cosh E + cos p) : Low 3 R E p := by
  have hr : 0 ≤ R := zero_le_one.trans hR
  have hE' := he.trans (Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num))
  have hb := pow_le_pow_left₀ hE he 2
  rw [← Real.rpow_mul_natCast hr, Nat.cast_two,
    show -(1/4:ℝ)*2 = -(1/2:ℝ) by norm_num] at hb
  refine ⟨hE, he, (speed hE hE' hp h).trans ?_⟩
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone
end
