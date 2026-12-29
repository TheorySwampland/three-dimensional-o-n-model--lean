module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Two mean value estimates on the symmetric unit interval, without a global continuity assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip

open Set

variable {D : ℝ → ℝ} {t C : ℝ}

theorem intermediate (ht : |t| ≤ 1)
    (hD : ∀ x : ℝ, |x| ≤ 1 → DifferentiableAt ℝ D x) :
    ∃ s, |s| ≤ |t| ∧ D t - D 0 = deriv D s * t := by
  rcases lt_trichotomy 0 t with h | h | h
  · have hs (x : ℝ) (hx : x ∈ Icc 0 t) : |x| ≤ |t| := by
      rw [abs_of_nonneg hx.1,abs_of_pos h]
      exact hx.2
    obtain ⟨s,hs',he⟩ := exists_deriv_eq_slope D h
      (fun x hx => (hD x ((hs x hx).trans ht)).continuousAt.continuousWithinAt)
      (fun x hx => (hD x ((hs x (Ioo_subset_Icc_self hx)).trans ht)).differentiableWithinAt)
    refine ⟨s,hs _ (Ioo_subset_Icc_self hs'),?_⟩
    rw [he,sub_zero,div_mul_cancel₀ _ h.ne']
  · exact ⟨0,by simp [← h],by rw [← h,mul_zero,sub_self]⟩
  have hs (x : ℝ) (hx : x ∈ Icc t 0) : |x| ≤ |t| := by
    rw [abs_of_nonpos hx.2,abs_of_neg h]
    exact neg_le_neg hx.1
  obtain ⟨s,hs',he⟩ := exists_deriv_eq_slope D h
    (fun x hx => (hD x ((hs x hx).trans ht)).continuousAt.continuousWithinAt)
    (fun x hx => (hD x ((hs x (Ioo_subset_Icc_self hx)).trans ht)).differentiableWithinAt)
  refine ⟨s,hs _ (Ioo_subset_Icc_self hs'),?_⟩
  have hd := (eq_div_iff (sub_pos.mpr h).ne').mp he
  linarith only [hd]

theorem error_le (ht : |t| ≤ 1)
    (hD : ∀ x : ℝ, |x| ≤ 1 → DifferentiableAt ℝ D x)
    (hD' : ∀ x : ℝ, |x| ≤ 1 → DifferentiableAt ℝ (deriv D) x)
    (hb : ∀ x : ℝ, |x| ≤ 1 → |deriv (deriv D) x| ≤ C) :
    |D t - D 0 - deriv D 0 * t| ≤ C * t^2 := by
  obtain ⟨s,hs,he⟩ := intermediate ht hD
  obtain ⟨u,hu,hg⟩ := intermediate (hs.trans ht) hD'
  have h := hb u ((hu.trans hs).trans ht)
  rw [he,← sub_mul,hg,abs_mul,abs_mul,← sq_abs t,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h hs (abs_nonneg _) ((abs_nonneg _).trans h)) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip
end
