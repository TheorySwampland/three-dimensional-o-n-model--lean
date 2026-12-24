module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Curve
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.Exponential

/-! Upper bounds to second order for the integral of a perturbed weight. For an
imaginary rotation the second order is half of the curvature -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane

theorem exp_second (y : ℝ) : Real.exp y ≤ 1 + y + y ^ 2 * Real.exp |y| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (y : ℂ) 2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have h1 := (Complex.abs_re_le_norm _).trans h
  have h2 : (Complex.exp (y : ℂ) - ∑ m ∈ Finset.range 2, (y : ℂ) ^ m / (m.factorial : ℂ)).re =
      Real.exp y - (1 + y) := by
    simp [Finset.sum_range_succ, ← Complex.ofReal_exp]
  rw [h2] at h1
  linarith [le_abs_self (Real.exp y - (1 + y))]

/-- The real part of the exponential when the real part of the exponent is of second order. -/
theorem re_exp_le {A B s c : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hc : 0 ≤ c) (hA : |A| ≤ s ^ 2 * c)
    (hB : |B| ≤ s * c) : (Complex.exp ((A : ℂ) + Complex.I * (B : ℂ))).re ≤
      1 + A - B ^ 2 / 2 + s ^ 4 * (c ^ 2 + c ^ 3 + 16 * c ^ 4 * Real.exp (2 * c)) := by
  let z : ℂ := (A : ℂ) + Complex.I * (B : ℂ)
  have hz : ‖z‖ ≤ s * (2 * c) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h2 : s ^ 2 * c ≤ s * c := mul_le_mul_of_nonneg_right (by nlinarith) hc
    linarith
  have h := (Complex.abs_re_le_norm _).trans (Complex.norm_exp_sub_sum_le_norm_mul_exp z 4)
  have hs : (∑ m ∈ Finset.range 4, z ^ m / (m.factorial : ℂ)).re =
      1 + A + (A ^ 2 - B ^ 2) / 2 + (A ^ 3 - 3 * A * B ^ 2) / 6 := by
    have e1 : z ^ 2 = ((A ^ 2 - B ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * A * B : ℝ) : ℂ) := by
      simp only [z]
      push_cast
      linear_combination (B : ℂ) ^ 2 * Complex.I_sq
    have e2 : z ^ 3 = ((A ^ 3 - 3 * A * B ^ 2 : ℝ) : ℂ) +
        Complex.I * ((3 * A ^ 2 * B - B ^ 3 : ℝ) : ℂ) := by
      rw [pow_succ, e1]
      simp only [z]
      push_cast
      linear_combination (2 * (A : ℂ) * B ^ 2 + Complex.I * (B : ℂ) ^ 3 - Complex.I * (B : ℂ) ^ 3) *
        Complex.I_sq
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one, e1, e2]
    have e3 : (((0 + 1) * 1 : ℕ) : ℂ) = ((1:ℝ) : ℂ) := by norm_num
    have e4 : (((1 + 1) * ((0 + 1) * 1) : ℕ) : ℂ) = ((2:ℝ) : ℂ) := by norm_num
    have e5 : (((2 + 1) * ((1 + 1) * ((0 + 1) * 1)) : ℕ) : ℂ) = ((6:ℝ) : ℂ) := by norm_num
    rw [e3, e4, e5]
    simp only [Complex.add_re, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, z]
    norm_num
  rw [Complex.sub_re, hs] at h
  have h2 := (abs_le.mp h).2
  have hA2 : A ^ 2 ≤ s ^ 4 * c ^ 2 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hA 2).trans_eq (by ring)
  have hB2 : B ^ 2 ≤ s ^ 2 * c ^ 2 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hB 2).trans_eq (by ring)
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have h3 : A ^ 3 - 3 * A * B ^ 2 ≤ 4 * (s ^ 4 * c ^ 3) := by
    have h4 : |A * B ^ 2| ≤ s ^ 4 * c ^ 3 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg B)]
      exact (mul_le_mul hA hB2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
    have h5 : |A ^ 3| ≤ s ^ 4 * c ^ 3 := by
      rw [abs_pow]
      calc
        _ ≤ (s ^ 2 * c) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hA 3
        _ = s ^ 2 * (s ^ 4 * c ^ 3) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hs2
    linarith [abs_le.mp h4, abs_le.mp h5]
  have h6 : ‖z‖ ^ 4 * Real.exp ‖z‖ ≤ s ^ 4 * (16 * c ^ 4 * Real.exp (2 * c)) := by
    calc
      _ ≤ (s * (2 * c)) ^ 4 * Real.exp (2 * c) := mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) hz 4) (Real.exp_le_exp.mpr (hz.trans
          (mul_le_of_le_one_left (by positivity) h1))) (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have h7 : 0 ≤ s ^ 4 * c ^ 2 := by positivity
  have h8 : 0 ≤ s ^ 4 * c ^ 3 := by positivity
  change (Complex.exp z).re ≤ _
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
