module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Expectation

/-! A weighted square can be estimated with a fixed exponential moment and a squared
logarithmic loss. The argument applies to each posterior separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information

variable {v w X : ℝ}

theorem weighted_normalized (hv : 0 < v) (hw : 0 ≤ w) (hw1 : w ≤ 1) (y : ℝ) :
    w * y ^ 2 ≤ 4 * Real.log v ^ 2 * w + 16 * v * (Real.exp y + Real.exp (-y)) := by
  have hy := abs_nonneg y
  rcases le_total |y| (-2 * Real.log v) with h | h
  · have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h 2) hw
    rw [sq_abs] at h₂
    exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  · have h₁ : |y| / 4 ≤ Real.exp (|y| / 4) := by linarith [Real.add_one_le_exp (|y| / 4)]
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    rw [div_pow, sq_abs, ← Real.exp_natCast_mul] at h₂
    have h₃ : Real.exp ((2 : ℕ) * (|y| / 4)) ≤ v * (Real.exp y + Real.exp (-y)) := by
      have h₄ : Real.exp |y| ≤ Real.exp y + Real.exp (-y) := by
        rcases le_total 0 y with h' | h'
        · rw [abs_of_nonneg h']
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [abs_of_nonpos h']
          exact le_add_of_nonneg_left (Real.exp_pos _).le
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h₄ hv.le)
      rw [← Real.exp_log hv, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      linarith
    have hw' := mul_le_of_le_one_left (sq_nonneg y) hw1
    exact le_add_of_nonneg_of_le (by positivity) (by linarith)

theorem weighted_square (hv : 0 < v) (hX : 0 < X) (hw : 0 ≤ w) (hw1 : w ≤ 1) (y : ℝ) :
    w * y ^ 2 ≤ 4 * X * Real.log v ^ 2 * w + 16 * X * v *
      (Real.exp ((Real.sqrt X)⁻¹ * y) + Real.exp (-(Real.sqrt X)⁻¹ * y)) := by
  have h := mul_le_mul_of_nonneg_left (weighted_normalized hv hw hw1 ((Real.sqrt X)⁻¹ * y)) hX.le
  rw [mul_pow, inv_pow, Real.sq_sqrt hX.le] at h
  have he : X * (w * (X⁻¹ * y ^ 2)) = w * y ^ 2 := by field_simp
  rw [he] at h
  refine h.trans_eq ?_
  rw [neg_mul]
  ring

theorem weighted_expectation {Ω : Type} [TopologicalSpace Ω] (E : Expectation Ω)
    (hv : 0 < v) (hX : 0 < X) (hw : 0 ≤ w) (hw1 : w ≤ 1) {f : Ω → ℝ} (hf : Continuous f) :
    w * E (fun x => f x ^ 2) ≤ 4 * X * Real.log v ^ 2 * w + 16 * X * v *
      (E (fun x => Real.exp ((Real.sqrt X)⁻¹ * f x)) +
       E (fun x => Real.exp (-(Real.sqrt X)⁻¹ * f x))) := by
  let g (a : ℝ) (x : Ω) := Real.exp (a * f x)
  have hg (a : ℝ) : Continuous (g a) := (hf.const_mul _).rexp
  let z := (Real.sqrt X)⁻¹
  have ht : Continuous fun x => g z x + g (-z) x := (hg z).add (hg (-z))
  rw [← E.mul w (F := fun x => f x ^ 2) (hf.pow 2), ← E.add (hg z) (hg (-z)),
    ← E.mul _ ht, ← E.const (4 * X * Real.log v ^ 2 * w),
    ← E.add continuous_const (ht.const_mul _)]
  exact E.mono ((hf.pow 2).const_mul w) (continuous_const.add (ht.const_mul _)) fun x =>
    weighted_square hv hX hw hw1 (f x)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information
end
