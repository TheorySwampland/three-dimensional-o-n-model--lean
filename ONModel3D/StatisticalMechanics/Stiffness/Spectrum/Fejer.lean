module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The squared modulus of a finite geometric sum of phases. Its integral
over one period is linear in the length. The part away from zero and the part
very close to zero have explicit bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum

open MeasureTheory Set
open scoped ComplexConjugate

/-- The sum of the first `n` powers of a phase. -/
def edge (n : ℕ) (t : ℝ) : ℂ := ∑ m ∈ Finset.range n, Complex.exp (Complex.I * (t * (m : ℝ) : ℝ))

/-- Its squared modulus. -/
def mode (n : ℕ) (t : ℝ) : ℝ := ‖edge n t‖ ^ 2

variable {n : ℕ} {s t : ℝ}

theorem mode_nonneg (n : ℕ) (t : ℝ) : 0 ≤ mode n t := sq_nonneg _

theorem continuous_mode (n : ℕ) : Continuous (mode n) := by
  unfold mode edge
  fun_prop

theorem mode_le (n : ℕ) (t : ℝ) : mode n t ≤ (n : ℝ) ^ 2 := by
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
  simp only [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]

theorem mode_eq (n : ℕ) (t : ℝ) : mode n t =
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, Real.cos ((((a : ℤ) - b : ℤ) : ℝ) * t) := by
  have h : ((mode n t : ℝ) : ℂ) = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
      Complex.exp (((((a : ℤ) - b : ℤ) : ℝ) * t : ℝ) * Complex.I) := by
    rw [mode, Complex.ofReal_pow, ← Complex.mul_conj', edge, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    push_cast
    ring
  have hr := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re] at hr
  exact hr

theorem integral_cosine (m : ℤ) : ∫ t in Icc (-Real.pi) Real.pi, Real.cos ((m : ℝ) * t) =
    if m = 0 then 2 * Real.pi else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
  split_ifs with h
  · subst m
    simp
    ring
  · rw [intervalIntegral.integral_comp_mul_left _ (Int.cast_ne_zero.mpr h), integral_cos,
      mul_neg, Real.sin_neg, Real.sin_int_mul_pi, neg_zero, sub_zero, smul_zero]

/-- The total mass over one period. -/
theorem integral_mode (n : ℕ) : ∫ t in Icc (-Real.pi) Real.pi, mode n t = 2 * Real.pi * n := by
  have hi (m : ℤ) : IntegrableOn (fun t => Real.cos ((m : ℝ) * t)) (Icc (-Real.pi) Real.pi) :=
    Continuous.integrableOn_Icc (by fun_prop)
  simp only [mode_eq]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi _]
  have h (a : ℕ) (ha : a ∈ Finset.range n) : ∫ t in Icc (-Real.pi) Real.pi,
      ∑ b ∈ Finset.range n, Real.cos ((((a : ℤ) - b : ℤ) : ℝ) * t) = 2 * Real.pi := by
    rw [integral_finsetSum _ fun b _ => hi _]
    simp only [integral_cosine, sub_eq_zero, Nat.cast_inj]
    rw [Finset.sum_ite_eq, ite_eq_left ha]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Away from zero the sum is bounded by the inverse distance. -/
theorem mode_far (n : ℕ) (ht : t ∈ Icc (-Real.pi) Real.pi) (h0 : t ≠ 0) :
    mode n t ≤ Real.pi ^ 2 / t ^ 2 := by
  let z := Complex.exp (Complex.I * t)
  have hz (m : ℕ) : Complex.exp (Complex.I * (t * (m : ℝ) : ℝ)) = z ^ m := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hn : ‖z‖ = 1 := by rw [show z = Complex.exp (t * Complex.I) by rw [mul_comm],
    Complex.norm_exp_ofReal_mul_I]
  have h1 : 2 * |t| / Real.pi ≤ ‖z - 1‖ := by
    have ha : |t / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_two]
      exact div_le_div_of_nonneg_right (abs_le.mpr ht) two_pos.le
    have hb := Real.mul_abs_le_abs_sin ha
    rw [abs_div, abs_two] at hb
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hb two_pos.le)
    ring
  have h2 : ‖edge n t‖ * ‖z - 1‖ ≤ 2 := by
    simp only [edge, hz]
    rw [← norm_mul, geom_sum_mul]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_pow, hn, one_pow, norm_one]
    norm_num
  have h3 : ‖edge n t‖ * |t| ≤ Real.pi := by
    have := (mul_le_mul_of_nonneg_left h1 (norm_nonneg (edge n t))).trans h2
    rw [mul_div_assoc', div_le_iff₀ Real.pi_pos] at this
    linarith only [this]
  rw [mode, le_div_iff₀ (by positivity), ← sq_abs t, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h3 2

/-- The mass at distance at least `s` from zero does not depend on the length. -/
theorem integral_far (n : ℕ) (hs : 0 < s) : ∫ t in Icc (-Real.pi) Real.pi,
    {t | s ≤ |t|}.indicator (mode n) t ≤ 2 * Real.pi ^ 3 / s := by
  have hm : MeasurableSet {t : ℝ | s ≤ |t|} := (isClosed_le continuous_const continuous_abs).measurableSet
  have hi : Integrable fun t : ℝ => 2 * Real.pi ^ 2 / s ^ 2 * (1 + (t / s) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_div hs.ne').const_mul _
  have hle : ∀ t ∈ Icc (-Real.pi) Real.pi, {t | s ≤ |t|}.indicator (mode n) t ≤
      2 * Real.pi ^ 2 / s ^ 2 * (1 + (t / s) ^ 2)⁻¹ := by
    intro t ht
    by_cases h : s ≤ |t|
    · rw [indicator_of_mem (s := {t | s ≤ |t|}) h]
      have h0 : 0 < |t| := hs.trans_le h
      refine (mode_far n ht (abs_pos.mp h0)).trans ?_
      have h1 : s ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ hs.le h 2
      have h2 : 0 < t ^ 2 := (by positivity : 0 < s ^ 2).trans_le h1
      have he : 2 * Real.pi ^ 2 / s ^ 2 * (1 + (t / s) ^ 2)⁻¹ = 2 * Real.pi ^ 2 / (s ^ 2 + t ^ 2) := by
        field_simp
      rw [he, div_le_div_iff₀ h2 (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg Real.pi)]
    · rw [indicator_of_notMem (s := {t | s ≤ |t|}) h]
      positivity
  refine (setIntegral_mono_on ((continuous_mode n).integrableOn_Icc.indicator hm)
    hi.integrableOn measurableSet_Icc hle).trans ?_
  refine (setIntegral_le_integral hi (.of_forall fun t => by positivity)).trans_eq ?_
  rw [integral_const_mul, Measure.integral_comp_div (fun t : ℝ => (1 + t ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, abs_of_pos hs, smul_eq_mul]
  field_simp

/-- The mass at distance at most `s` from zero. -/
theorem integral_near (n : ℕ) (hs : 0 ≤ s) : ∫ t in Icc (-Real.pi) Real.pi,
    {t | |t| ≤ s}.indicator (mode n) t ≤ 2 * s * n ^ 2 := by
  have he : {t : ℝ | |t| ≤ s} = Icc (-s) s := by
    ext t
    exact abs_le (a := t) (b := s)
  have hi : Integrable ((Icc (-s) s).indicator fun _ => (n : ℝ) ^ 2) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  rw [he]
  refine (setIntegral_mono_on ((continuous_mode n).integrableOn_Icc.indicator measurableSet_Icc)
    hi.integrableOn measurableSet_Icc fun t _ => indicator_le_indicator (mode_le n t)).trans ?_
  refine (setIntegral_le_integral hi (.of_forall fun t =>
    indicator_nonneg (fun _ _ => sq_nonneg _) t)).trans_eq ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le
    (by linarith), smul_eq_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum
end
