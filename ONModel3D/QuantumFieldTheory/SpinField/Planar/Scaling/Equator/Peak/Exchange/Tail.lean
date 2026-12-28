module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange.Edge
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Moving the two curvature cutoffs inwards costs only the tails of
the integrable majorant after both affine cancellations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange

open Curvature Real Set MeasureTheory

def tail (z s : ℝ) : ℝ :=
  (Ioc 0 (4 * exp (-z))).indicator (fun r : ℝ => r ^ (-(3 / 4) : ℝ)) s +
    (Ioi (exp z / 2)).indicator (fun r : ℝ => r ^ (-(3 / 2) : ℝ)) s

variable {x z s M C a b : ℝ} {f : ℝ → ℝ}

theorem tail_integral (hz : 4 ≤ exp z) :
    IntegrableOn (tail z) (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), tail z s) ≤ 20 * exp (-(z / 4)) := by
  have hp : 0 < 4 * exp (-z) := by positivity
  have h₁ : IntegrableOn (fun r : ℝ => r ^ (-(3 / 4) : ℝ)) (Ioc 0 (4 * exp (-z))) :=
    Iff.mpr integrableOn_Ioc_iff_integrableOn_Ioo
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hp).mpr (by norm_num))
  have h₂ := integrableOn_Ioi_rpow_of_lt (show -(3 / 2 : ℝ) < -1 by norm_num)
    (half_pos (exp_pos z))
  have hi := (integrable_indicator_iff measurableSet_Ioc).mpr h₁
  have hj := (integrable_indicator_iff measurableSet_Ioi).mpr h₂
  refine ⟨(hi.add hj).integrableOn, ?_⟩
  have ht (s : ℝ) (hs : s ∉ Ioi (0 : ℝ)) : tail z s = 0 := by
    rw [tail, indicator_of_notMem (show s ∉ Ioc 0 (4 * exp (-z)) from fun h => hs h.1),
      indicator_of_notMem (show s ∉ Ioi (exp z / 2) from fun h =>
        hs ((half_pos (exp_pos _)).trans h)), zero_add]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero ht]
  unfold tail
  rw [integral_add hi hj, integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioi, ← intervalIntegral.integral_of_le hp.le,
    integral_rpow (Or.inl (by norm_num)), integral_Ioi_rpow_of_lt (by norm_num)
      (half_pos (exp_pos z)), show -(3 / 4 : ℝ) + 1 = 1 / 4 by norm_num,
    show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.zero_rpow (by norm_num)]
  have hl : exp (-z) ≤ 4 * exp (-z) := le_mul_of_one_le_left (exp_pos _).le (by norm_num)
  linarith only [low_power ⟨hl, le_rfl⟩, high_power hz le_rfl]

theorem restrict_expansion (hz : 4 ≤ exp z) (h : z ≤ x) (hf : Expansion C x f a b) :
    Expansion C z f a b where
  measurable := hf.measurable
  deep := by linarith only [hz]
  constant := hf.constant
  linear := hf.linear
  small _ hs := hf.small _ ⟨(exp_le_exp.mpr (neg_le_neg h)).trans hs.1, hs.2⟩
  large _ hs := hf.large _ ⟨hs.1, hs.2.trans (exp_le_exp.mpr h)⟩

private theorem same (w : Cutoff) (h : z ≤ x)
    (hl : 4 * exp (-z) ≤ s) (hr : s ≤ exp z / 2) :
    w.adjusted x f a b s = regular f a b s := by
  have h₁ := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg h))
    (show (0 : ℝ) ≤ 4 by norm_num)).trans hl
  have h₂ : 2 * s ≤ exp x := (by linarith only [hr] : 2 * s ≤ exp z).trans (exp_le_exp.mpr h)
  dsimp only [Cutoff.adjusted, regular, dilate]
  rw [w.on _ ((le_div_iff₀ (exp_pos _)).mpr h₁), upper_one h₂, one_mul, one_mul]

theorem adjusted_diff (w : Cutoff) (hm : 1 ≤ M) (hw : ∀ t, |w.w t| ≤ M)
    (hz : 4 ≤ exp z) (h : z ≤ x) (hf : Expansion C x f a b) (hs : 0 < s) :
    ‖w.adjusted x f a b s - w.adjusted z f a b s‖ ≤ (6 * M * C) * tail z s := by
  have ht : ‖w.adjusted x f a b s - w.adjusted z f a b s‖ ≤
      (6 * M * C) * majorant s := by
    refine (norm_sub_le _ _).trans ?_
    linarith only [hf.adjusted_le w hm hw hs, (restrict_expansion hz h hf).adjusted_le w hm hw hs]
  rcases le_or_gt s (4 * exp (-z)) with hl | hl
  · have h₁ := hl.trans (gap hz).1
    have h₂ : s ∉ Ioi (exp z / 2) := not_lt.mpr (h₁.trans (gap hz).2)
    rw [tail, indicator_of_mem (show s ∈ Ioc 0 (4 * exp (-z)) from ⟨hs, hl⟩),
      indicator_of_notMem h₂, add_zero]
    rwa [majorant, ite_eq_left h₁] at ht
  have h₀ : s ∉ Ioc 0 (4 * exp (-z)) := fun h => hl.not_ge h.2
  rw [tail, indicator_of_notMem h₀, zero_add]
  rcases le_or_gt s (exp z / 2) with hr | hr
  · rw [indicator_of_notMem (show s ∉ Ioi (exp z / 2) from not_lt.mpr hr),
      same w h hl.le hr, same w le_rfl hl.le hr, sub_self, norm_zero, mul_zero]
  · rw [indicator_of_mem (show s ∈ Ioi (exp z / 2) from hr)]
    rwa [majorant, ite_eq_right (not_le.mpr ((gap hz).2.trans_lt hr))] at ht

theorem restrict_reading (w : Cutoff) (hm : 1 ≤ M) (hw : ∀ t, |w.w t| ≤ M)
    (hz : 4 ≤ exp z) (h : z ≤ x) (hf : Controlled C x f) :
    |w.reading x f - w.reading z f| ≤
      (120 * π ^ 2 * M * C) * exp (-(z / 4)) := by
  obtain ⟨a, b, h₁⟩ := hf
  have h₂ := restrict_expansion hz h h₁
  obtain ⟨hi, ht⟩ := tail_integral hz
  rw [w.reading_eq (h₁.integrable w), w.reading_eq (h₂.integrable w),
    ← mul_sub, ← integral_sub (h₁.integrable w) (h₂.integrable w),
    abs_mul, abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs]
  have hp := h₁.nonneg
  have hm' := zero_le_one.trans hm
  have he : (∫ t in Ioi (0 : ℝ), (6 * M * C) * tail z t) ≤
      (6 * M * C) * (20 * exp (-(z / 4))) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  refine (mul_le_mul_of_nonneg_left
    ((norm_integral_le_of_norm_le (hi.const_mul (6 * M * C)) ?_).trans he) (sq_nonneg _)).trans_eq
    (by ring)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hs using adjusted_diff w hm hw hz h h₁ hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange
