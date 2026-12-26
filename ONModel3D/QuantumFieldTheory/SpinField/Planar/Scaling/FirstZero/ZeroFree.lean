module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville

/-! An entire function without zeros admits a normalized logarithm.
An exponential bound on the original function gives linear growth
of the logarithm, so its derivative is bounded on the whole plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Complex Metric Set

private theorem entire_log {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h0 : F 0 = 1) (hne : ∀ w, F w ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧ ∀ w, F w = exp (g w) := by
  have hd : Differentiable ℂ (deriv F) := fun z => (hF.analyticAt z).deriv.differentiableAt
  obtain ⟨g, hg0, hg⟩ := (hd.div hF hne).isExactOn_univ.with_val_at 0 0
  have hg' (w : ℂ) : HasDerivAt g (deriv F w / F w) w := hg w (mem_univ _)
  refine ⟨g, fun w => (hg' w).differentiableAt, hg0, fun w => ?_⟩
  have hz (z : ℂ) : HasDerivAt (fun u => F u * exp (-g u)) 0 z := by
    refine ((hF z).hasDerivAt.mul (hg' z).neg.cexp).congr_deriv ?_
    field_simp [hne z]
    ring
  have he := is_const_of_deriv_eq_zero (fun z => (hz z).differentiableAt)
    (fun z => (hz z).deriv) w 0
  simpa only [h0, hg0, neg_zero, exp_zero, one_mul, exp_neg, ← div_eq_mul_inv,
    div_eq_one_iff_eq (exp_ne_zero _)] using he

private theorem log_norm_bound {g : ℂ → ℂ} {C : ℝ} (hg : Differentiable ℂ g)
    (h0 : g 0 = 0) (hC : 0 ≤ C) (h : ∀ w, (g w).re ≤ C * ‖w‖) (w : ℂ) :
    ‖g w‖ ≤ 4 * (C + 1) * ‖w‖ := by
  by_cases hw : w = 0
  · simp [hw, h0]
  have hw' := norm_pos_iff.mpr hw
  have hR : 0 < 2 * ‖w‖ := by positivity
  have hm : MapsTo g (ball 0 (2 * ‖w‖)) {z | z.re ≤ (C + 1) * (2 * ‖w‖)} := by
    intro z hz
    exact (h z).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (mem_ball_zero_iff.mp hz).le (norm_nonneg _) (by positivity))
  refine (borelCaratheodory_zero (by positivity) hg.differentiableOn hm hR
    (mem_ball_zero_iff.mpr (by linarith only [hw'])) h0).trans_eq ?_
  rw [show 2 * ‖w‖ - ‖w‖ = ‖w‖ by ring, mul_div_cancel_right₀ _ hw'.ne']
  ring

private theorem linear_of_growth {g : ℂ → ℂ} {M : ℝ} (hg : Differentiable ℂ g)
    (h0 : g 0 = 0) (hM : 0 ≤ M) (hb : ∀ w, ‖g w‖ ≤ M * ‖w‖) :
    ∀ w, g w = deriv g 0 * w := by
  have hd : Differentiable ℂ (deriv g) := fun z => (hg.analyticAt z).deriv.differentiableAt
  have hc : Bornology.IsBounded (range (deriv g)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨2 * M, ?_⟩
    rintro _ ⟨z, rfl⟩
    let R := 1 + ‖z‖
    have hR : 0 < R := by unfold R; positivity
    have hs (w : ℂ) (hw : w ∈ sphere z R) : ‖g w‖ ≤ 2 * M * R := by
      have hw' : ‖w‖ ≤ R + ‖z‖ := by
        rw [← mem_sphere_iff_norm.mp hw]
        simpa only [sub_add_cancel] using norm_add_le (w - z) z
      rw [mul_comm 2 M, mul_assoc]
      exact (hb w).trans (mul_le_mul_of_nonneg_left (by unfold R at *; linarith only [hw']) hM)
    exact (norm_deriv_le_of_forall_mem_sphere_norm_le hR hg.diffContOnCl hs).trans_eq
      (mul_div_cancel_right₀ _ hR.ne')
  have hz (z : ℂ) : HasDerivAt (fun w => g w - deriv g 0 * w) 0 z := by
    refine ((hg z).hasDerivAt.sub ((hasDerivAt_id' z).const_mul (deriv g 0))).congr_deriv ?_
    rw [hd.apply_eq_apply_of_bounded hc z 0, mul_one, sub_self]
  intro w
  have he := is_const_of_deriv_eq_zero (fun z => (hz z).differentiableAt)
    (fun z => (hz z).deriv) w 0
  simpa only [h0, mul_zero, sub_zero, sub_eq_zero] using he

theorem zeroFree_linear {F : ℂ → ℂ} {C : ℝ} (hF : Differentiable ℂ F)
    (h0 : F 0 = 1) (hne : ∀ w, F w ≠ 0) (hC : 0 ≤ C)
    (hb : ∀ w, ‖F w‖ ≤ Real.exp (C * ‖w‖)) :
    ∃ a : ℂ, ∀ w, F w = Complex.exp (a * w) := by
  obtain ⟨g, hg, hg0, he⟩ := entire_log hF h0 hne
  have hr (w : ℂ) : (g w).re ≤ C * ‖w‖ := by
    simpa only [he, norm_exp, Real.exp_le_exp] using hb w
  have hn := log_norm_bound hg hg0 hC hr
  have hl := linear_of_growth hg hg0 (by positivity : 0 ≤ 4 * (C + 1)) hn
  exact ⟨deriv g 0, fun w => (he w).trans (congrArg exp (hl w))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
