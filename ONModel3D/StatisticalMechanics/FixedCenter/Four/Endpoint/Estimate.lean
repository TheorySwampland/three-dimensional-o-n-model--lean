module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Moment

/-! The moment bound is uniform in the spin and in the tilt up to one.
For a fixed moment order, a sufficiently short observation interval
permits a wider Gaussian envelope in the central variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

theorem rate_nonneg (hp : 0 ≤ p) (t : ℝ) : 0 ≤ rate p t :=
  mul_nonneg hp (sub_nonneg.mpr (Real.one_le_cosh _))

theorem cost_nonneg (hp : 0 ≤ p) : 0 ≤ cost p :=
  add_nonneg (mul_nonneg hp (Real.cosh_pos _).le) (by positivity)

theorem rate_le (hp : 0 ≤ p) (ht : |t| ≤ 1) :
    rate p t + rate p t ^ 2 / 2 ≤ cost p := by
  have hc := Real.cosh_le_cosh.mpr (ht.trans_eq abs_one.symm)
  have hr : rate p t ≤ p * Real.cosh 1 :=
    mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans hc) hp
  exact add_le_add hr (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (rate_nonneg hp t) hr _) (by norm_num))

theorem moment_le (hp : 0 ≤ p) (ht : |t| ≤ 1) (hA : ‖A‖ ≤ 1) (C : ℂ) (hs : 0 ≤ s) :
    (∫ Z, ‖q t A C Z‖ ^ p ∂law s (A * conj C)) ≤
      Real.exp (cost p * (‖C‖ + s*‖C‖^2)) := by
  have hd : ‖A * conj C‖ ≤ ‖C‖ := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) hA
  have hr := rate_nonneg hp t
  have hk := rate_le hp ht
  have hk' : rate p t ≤ cost p := (le_add_of_nonneg_right (by positivity)).trans hk
  rw [moment _ _ _ _ hs, Real.exp_le_exp, mul_add]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hd) hr).trans
      (mul_le_mul_of_nonneg_right hk' (norm_nonneg _))
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hk hs)
    (pow_le_pow_left₀ (norm_nonneg _) hd _) (sq_nonneg _) (mul_nonneg (cost_nonneg hp) hs)

def envelope (p s : ℝ) (C : ℂ) := Real.exp (cost p * (‖C‖ + s * ‖C‖^2))

def cap (β p : ℝ) (a : ℂ) := 4 * Real.exp (4 * β * (cost p)^2 + ‖a‖^2/(2*β))

theorem envelope_pos (p s : ℝ) (C : ℂ) : 0 < envelope p s C := Real.exp_pos _

theorem continuous_envelope (p s : ℝ) : Continuous (envelope p s) := by
  unfold envelope
  fun_prop

theorem continuous_cap (β p : ℝ) : Continuous (cap β p) := by
  unfold cap
  fun_prop

theorem central_exponent (hβ : 0 < β) (hb : cost p * s ≤ 1/(16*β)) (a C : ℂ) :
    -‖C-a‖^2/(2*β) + cost p * (‖C‖ + s * ‖C‖^2) ≤
      4 * β * (cost p)^2 + ‖a‖^2/(2*β) + -‖C‖^2/(2*(4*β)) := by
  have hm : ‖C‖^2 ≤ 2 * ‖C-a‖^2 + 2 * ‖a‖^2 := by
    have h := norm_add_le (C-a) a
    rw [sub_add_cancel] at h
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖C-a‖ - ‖a‖)]
  have ht := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 16*β)).mp hb)
    (sq_nonneg ‖C‖)
  field_simp
  linarith only [hm, ht, sq_nonneg (‖C‖ - 8 * β * cost p)]

theorem envelope_le (hβ : 0 < β) (hb : cost p * s ≤ 1/(16*β)) (a C : ℂ) :
    Normal.pdf β a C * envelope p s C ≤ cap β p a * Normal.pdf (4*β) 0 C := by
  rw [Normal.pdf, Normal.pdf, envelope, cap, sub_zero, mul_assoc, ← Real.exp_add,
    mul_mul_mul_comm 4, ← Real.exp_add]
  have h : 4 * (2*Real.pi*(4*β))⁻¹ = (2*Real.pi*β)⁻¹ := by
    field_simp
  rw [h]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (central_exponent hβ hb a C)) (by positivity)

theorem envelope_integral (hβ : 0 < β) (hb : cost p * s ≤ 1/(16*β)) (a : ℂ) :
    Integrable (envelope p s) (Normal.gauss β a) ∧
      (∫ C, envelope p s C ∂Normal.gauss β a) ≤ cap β p a := by
  have hv : 0 < 4*β := by positivity
  have hi := (Normal.integrable_pdf hv 0).const_mul (cap β p a)
  have hj : Integrable (fun C => Normal.pdf β a C * envelope p s C) := by
    refine hi.mono' (((Normal.continuous_pdf_right _ _).mul
      (continuous_envelope _ _)).aestronglyMeasurable) (ae_of_all _ fun C => ?_)
    rw [Real.norm_of_nonneg (mul_pos (Normal.pdf_pos hβ a C) (envelope_pos _ _ _)).le]
    exact envelope_le hβ hb a C
  rw [Normal.integrable_gauss_iff hβ, Normal.integral_gauss hβ]
  simp only [smul_eq_mul]
  refine ⟨hj, (integral_mono hj hi (envelope_le hβ hb a)).trans_eq ?_⟩
  rw [integral_const_mul, Normal.integral_pdf hv, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
