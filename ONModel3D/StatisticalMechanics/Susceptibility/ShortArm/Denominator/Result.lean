module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Denominator.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! A small imaginary part preserves at least half of the partition
function for the real part of the perturbed action. The real part is
unrestricted, so the estimates are uniform in the real fields. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Denominator

open MeasureTheory LeeYang
open Response (Z avg curve)

variable {I : Type*} [Fintype I] {N : ℕ+}
  {H : (I → Spin N) → ℝ} {f X Y : (I → Spin N) → ℂ}

theorem lower (hH : Continuous H) (hf : Continuous f) (hi : ∀ σ, |(f σ).im| ≤ 1/4) :
    partition (fun σ => H σ + (f σ).re) / 2 ≤ (Z H f).re := by
  have hw := continuous_weight hH hf
  have he : (Z H f).re = ∫ σ, (Complex.exp ((H σ : ℂ) + f σ)).re ∂prior I N :=
    (integral_re (hw.integrable_of_hasCompactSupport (.of_compactSpace _))).symm
  have hr : Continuous fun σ => Real.exp (H σ + (f σ).re) / 2 :=
    (hH.add (Complex.continuous_re.comp hf)).rexp.div_const _
  rw [he, partition, ← integral_div]
  refine integral_mono (hr.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((Complex.continuous_re.comp hw).integrable_of_hasCompactSupport (.of_compactSpace _))
    fun σ => ?_
  simp only [Complex.exp_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_add]
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ Real.one_sub_sq_div_two_le_cos)
    (Real.exp_pos _).le
  have hs := pow_le_pow_left₀ (abs_nonneg _) (hi σ) 2
  rw [sq_abs] at hs
  linarith only [hs]

theorem nonzero (hH : Continuous H) (hf : Continuous f) (hi : ∀ σ, |(f σ).im| ≤ 1/4) :
    Z H f ≠ 0 := by
  have hp := LeeYang.partition_pos (hH.add (Complex.continuous_re.comp hf))
  exact norm_pos_iff.mp (((half_pos hp).trans_le (lower hH hf hi)).trans_le
    (Complex.re_le_norm _))

theorem avg_le (hH : Continuous H) (hf : Continuous f) (hi : ∀ σ, |(f σ).im| ≤ 1/4)
    {M : ℝ} (hM : 0 ≤ M) (hx : ∀ σ, ‖X σ‖ ≤ M) : ‖avg H f X‖ ≤ 2 * M := by
  have hu : Continuous fun σ => Real.exp (H σ + (f σ).re) :=
    (hH.add (Complex.continuous_re.comp hf)).rexp
  have hb : partition (fun σ => H σ + (f σ).re) ≤ 2 * ‖Z H f‖ :=
    (div_le_iff₀' zero_lt_two).mp ((lower hH hf hi).trans (Complex.re_le_norm _))
  rw [avg, norm_div, div_le_iff₀ (norm_pos_iff.mpr (nonzero hH hf hi))]
  refine le_trans (b := M * partition (fun σ => H σ + (f σ).re)) ?_ ?_
  · rw [partition, ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((hu.const_mul M).integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ fun σ => ?_)
    simp only [norm_mul, Complex.norm_exp, Complex.add_re, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right (hx σ) (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_left hb hM).trans_eq (by ring)

theorem curve_le (hH : Continuous H) (hf : Continuous f) (hi : ∀ σ, |(f σ).im| ≤ 1/4)
    (_hx : Continuous X) (_hy : Continuous Y) {M : ℝ} (hM : 0 ≤ M)
    (hx' : ∀ σ, ‖X σ‖ ≤ 2) (hy' : ∀ σ, ‖Y σ‖ ≤ M) :
    (curve H f X Y).re ≤ 12 * M := by
  have hp : ∀ σ, ‖Y σ * X σ‖ ≤ M * 2 := fun σ => by
    rw [norm_mul]
    exact mul_le_mul (hy' σ) (hx' σ) (norm_nonneg _) hM
  refine (Complex.re_le_norm _).trans ?_
  rw [curve]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (mul_le_mul (avg_le hH hf hi zero_le_two hx')
    (avg_le hH hf hi hM hy') (norm_nonneg _) (by norm_num))
    (avg_le hH hf hi (mul_nonneg hM zero_le_two) hp)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Denominator
