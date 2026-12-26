module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Gaussian

/-! Exact absolute moments of one tilt factor. The real exponent is
linear in the terminal observation. Its Gaussian second cumulant is
quadratic in the order of the moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

theorem norm_q (t : ℝ) (A C Z : ℂ) :
    ‖q t A C Z‖ = Real.exp ((Real.cosh t - 1) * (Z * conj (A * conj C)).re) := by
  rw [q_bend, bend, Complex.norm_exp, Complex.sub_re, Normal.dot_zero, Complex.ofReal_re,
    Normal.dot, neg_neg, Real.cosh_eq]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  congr 1
  ring

theorem norm_rpow_q (p t : ℝ) (A C Z : ℂ) :
    ‖q t A C Z‖ ^ p = Real.exp ((Z * conj ((rate p t : ℂ) * (A * conj C))).re) := by
  rw [norm_q, ← Real.exp_mul, map_mul (starRingEnd ℂ) (rate p t : ℂ), Complex.conj_ofReal,
    mul_left_comm Z, Complex.mul_re (rate p t : ℂ),
    Complex.ofReal_re, Complex.ofReal_im, rate]
  congr 1
  ring

theorem tilt_pdf (hs : 0 < s) (a u Z : ℂ) :
    Normal.pdf s a Z * Real.exp (Z * conj u).re =
      Real.exp ((a * conj u).re + s * ‖u‖^2/2) * Normal.pdf s (a + (s:ℂ)*u) Z := by
  rw [Normal.pdf_shift hs, mul_left_comm, ← Real.exp_add, sub_mul, Complex.sub_re]
  congr 2
  ring

theorem integrable_wave (s : ℝ) (a u : ℂ) :
    Integrable (fun Z => Real.exp (Z * conj u).re) (Normal.gauss s a) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [Normal.gauss_nonpos hs]
    exact integrable_dirac (by finiteness)
  rw [Normal.integrable_gauss_iff hs]
  simp only [smul_eq_mul, tilt_pdf hs]
  exact (Normal.integrable_pdf hs _).const_mul _

theorem integral_wave (hs : 0 ≤ s) (a u : ℂ) :
    (∫ Z, Real.exp (Z * conj u).re ∂Normal.gauss s a) =
      Real.exp ((a * conj u).re + s * ‖u‖^2/2) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp only [Normal.gauss_nonpos le_rfl, integral_dirac, zero_mul, zero_div, add_zero]
  rw [Normal.integral_gauss hs]
  simp only [smul_eq_mul, tilt_pdf hs, integral_const_mul, Normal.integral_pdf hs, mul_one]

theorem integrable_moment (p t : ℝ) (A C : ℂ) (s : ℝ) (a : ℂ) :
    Integrable (fun Z => ‖q t A C Z‖ ^ p) (Normal.gauss s a) := by
  simp only [norm_rpow_q]
  exact integrable_wave _ _ _

theorem wave_rate (s k : ℝ) (D : ℂ) :
    ((1 + (s:ℂ)*D) * conj ((k:ℂ)*D)).re + s * ‖(k:ℂ)*D‖^2/2 =
      k * D.re + (k + k^2/2) * s * ‖D‖^2 := by
  rw [map_mul, Complex.conj_ofReal, mul_left_comm, add_mul, one_mul,
    mul_assoc (s:ℂ), Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
  ring

theorem moment (p t : ℝ) (A C : ℂ) (hs : 0 ≤ s) :
    (∫ Z, ‖q t A C Z‖ ^ p ∂law s (A * conj C)) =
      Real.exp (rate p t * (A * conj C).re +
        (rate p t + rate p t ^ 2 / 2) * s * ‖A * conj C‖^2) := by
  simp only [norm_rpow_q, law, integral_wave hs, wave_rate]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
