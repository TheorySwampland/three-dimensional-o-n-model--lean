module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounds are imposed only at curvatures in the actual moving window.
After the two cancellations, the exponents at zero and infinity are
respectively `-3/4` and `-3/2`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature

open Filter Real Set MeasureTheory
open scoped Topology

/-- Only a linear upper-end bound is needed for convergence of the
regularized integral. The square-root estimate implies it. -/
structure Expansion (C x : ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop where
  measurable : Measurable f
  deep : 2 ≤ exp x
  constant : |a| ≤ C
  linear : |b| ≤ C
  small : ∀ s ∈ Icc (exp (-x)) 1, |f s - (a + b * s)| ≤ C * s ^ (7 / 4 : ℝ)
  large : ∀ s ∈ Icc 1 (exp x), |f s| ≤ C * s

def Controlled (C x : ℝ) (f : ℝ → ℝ) : Prop := ∃ a b, Expansion C x f a b

def majorant (s : ℝ) : ℝ :=
  if s ≤ 1 then s ^ (-(3 / 4) : ℝ) else s ^ (-(3 / 2) : ℝ)

theorem majorant_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ majorant s := by
  unfold majorant
  split <;> exact (rpow_pos_of_pos hs _).le

theorem integrable_majorant : IntegrableOn majorant (Ioi 0) := by
  have h₁ : IntegrableOn (fun s : ℝ => s ^ (-(3 / 4) : ℝ)) (Ioc 0 1) :=
    Iff.mpr integrableOn_Ioc_iff_integrableOn_Ioo
      ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by norm_num))
  have h₂ := integrableOn_Ioi_rpow_of_lt (show -(3 / 2 : ℝ) < -1 by norm_num) one_pos
  have hl : IntegrableOn majorant (Ioc 0 1) :=
    h₁.congr_fun (fun _ hs => (ite_eq_left hs.2).symm) measurableSet_Ioc
  have hr : IntegrableOn majorant (Ioi 1) :=
    h₂.congr_fun (fun _ hs => (ite_eq_right (not_le.mpr hs)).symm) measurableSet_Ioi
  exact (hl.union hr).mono_set fun s hs =>
    (le_total s 1).elim (fun h => Or.inl ⟨hs, h⟩) (fun h =>
      (eq_or_lt_of_le h).elim (fun he => Or.inl ⟨hs, he.ge⟩) Or.inr)

variable {C M x a b : ℝ} {f : ℝ → ℝ}

theorem Expansion.nonneg (h : Expansion C x f a b) : 0 ≤ C :=
  (abs_nonneg _).trans h.constant

private theorem Expansion.large_sub (h : Expansion C x f a b) {s : ℝ} (hs : 1 ≤ s) :
    |upper x s * f s - (a + b * s)| ≤ 3 * C * s := by
  have hs₀ := zero_le_one.trans hs
  have hp : C ≤ C * s := le_mul_of_one_le_right h.nonneg hs
  have h₁ : |upper x s * f s| ≤ C * s := by
    rcases le_total s (exp x) with hl | hl
    · rw [abs_mul, upper, abs_of_nonneg (smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans
        (h.large _ ⟨hs, hl⟩)
    · rw [upper_zero hl, zero_mul, abs_zero]
      exact h.nonneg.trans hp
  have h₂ : |b * s| ≤ C * s := by
    rw [abs_mul, abs_of_nonneg hs₀]
    exact mul_le_mul_of_nonneg_right h.linear hs₀
  exact (abs_sub _ _).trans (by linarith only [h₁, h₂, h.constant, hp, abs_add_le a (b * s)])

private theorem Expansion.regular_le (h : Expansion C x f a b) {s : ℝ}
    (hs : exp (-x) ≤ s) :
    |regular (fun t => upper x t * f t) a b s| ≤ 3 * C * majorant s := by
  have hp := (exp_pos _).trans_le hs
  dsimp only [regular]
  rw [abs_mul, abs_of_nonneg (rpow_pos_of_pos hp _).le]
  rcases le_or_gt s 1 with hle | hle
  · rw [upper_one ((mul_le_of_le_one_right two_pos.le hle).trans h.deep), one_mul,
      majorant, ite_eq_left hle]
    refine (mul_le_mul_of_nonneg_right (h.small _ ⟨hs, hle⟩) (rpow_pos_of_pos hp _).le).trans ?_
    rw [mul_assoc, ← Real.rpow_add hp, show 7 / 4 + -(5 / 2 : ℝ) = -(3 / 4) by norm_num]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.nonneg]) (rpow_pos_of_pos hp _).le
  · rw [majorant, ite_eq_right hle.not_ge]
    refine (mul_le_mul_of_nonneg_right (h.large_sub hle.le) (rpow_pos_of_pos hp _).le).trans_eq ?_
    rw [mul_assoc, mul_comm s, ← Real.rpow_add_one hp.ne',
      show -(5 / 2 : ℝ) + 1 = -(3 / 2) by norm_num]

theorem Expansion.adjusted_le (h : Expansion C x f a b) (w : Cutoff)
    (hm : 1 ≤ M) (hw : ∀ s, |w.w s| ≤ M) {s : ℝ} (hs : 0 < s) :
    ‖w.adjusted x f a b s‖ ≤ M * (3 * C * majorant s) := by
  have hm' := zero_le_one.trans hm
  rw [Cutoff.adjusted, Real.norm_eq_abs, abs_mul]
  rcases le_total (exp (-x)) s with hp | hp
  · exact mul_le_mul (hw _) (h.regular_le hp) (abs_nonneg _) hm'
  · rw [dilate, w.off _ ((div_le_one (exp_pos _)).mpr hp), abs_zero, zero_mul]
    exact mul_nonneg hm' (mul_nonneg (mul_nonneg (by norm_num) h.nonneg) (majorant_nonneg hs))

theorem Expansion.integrable (h : Expansion C x f a b) (w : Cutoff) :
    IntegrableOn (w.adjusted x f a b) (Ioi 0) := by
  obtain ⟨M, hm, hw⟩ := w.bound
  refine ((integrable_majorant.const_mul (3 * C)).const_mul M).mono'
    (w.adjusted_measurable _ _ _ h.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using h.adjusted_le w hm hw hs

theorem Cutoff.bounded (w : Cutoff) (C : ℝ) :
    ∃ B : ℝ, ∀ x f, Controlled C x f → |w.reading x f| ≤ B := by
  obtain ⟨M, hm, hw⟩ := w.bound
  let g (s : ℝ) := M * (3 * C * majorant s)
  refine ⟨π ^ 2 * ∫ s in Ioi (0 : ℝ), g s, ?_⟩
  rintro x f ⟨a, b, h⟩
  rw [w.reading_eq (h.integrable w), abs_mul, abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply norm_integral_le_of_norm_le ((integrable_majorant.const_mul (3 * C)).const_mul M)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using h.adjusted_le w hm hw hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature
