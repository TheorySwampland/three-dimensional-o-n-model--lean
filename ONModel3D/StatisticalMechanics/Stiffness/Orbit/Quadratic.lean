module

public import ONModel3D.StatisticalMechanics.Stiffness.Definition
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville

/-! An entire function `M` without zeros, with `M z * M (-z) = exp (c z²)` and
quadratic growth of its logarithm, is the exponential of a quadratic polynomial,
continuity/orbit-score.md, end of section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Complex Filter Set Metric


/-- The even part of the logarithm is fixed and the odd part is linear. -/
theorem eq_exp_quadratic {M : ℂ → ℂ} (hM : Differentiable ℂ M) {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (h0 : M 0 = 1) (hs : ∀ z, M z * M (-z) = exp (c * z ^ 2))
    (hb : ∀ z, ‖M z‖ ≤ Real.exp (c * z.re ^ 2 + K * |z.re|)) (z : ℂ) :
    M z = exp (deriv M 0 * z + c / 2 * z ^ 2) := by
  have hne (z : ℂ) : M z ≠ 0 := left_ne_zero_of_mul (hs z ▸ exp_ne_zero _)
  have hM' : Differentiable ℂ (deriv M) := fun z => (hM.analyticAt z).deriv.differentiableAt
  obtain ⟨h, hh0, hh⟩ := (hM'.div hM hne).isExactOn_univ.with_val_at 0 0
  replace hh (z : ℂ) : HasDerivAt h (deriv M z / M z) z := hh z (mem_univ z)
  have hexp (z : ℂ) : M z = exp (h z) := by
    have hd (z : ℂ) : HasDerivAt (fun z => M z * exp (-h z)) 0 z := by
      convert ((hM z).hasDerivAt.mul (hh z).neg.cexp) using 1
      field_simp [hne z]
      ring
    have := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) z 0
    rw [h0, hh0, neg_zero, exp_zero, one_mul, exp_neg, ← div_eq_mul_inv,
      div_eq_one_iff_eq (exp_ne_zero _)] at this
    exact this
  let g : ℂ → ℂ := fun z => h z - c / 2 * z ^ 2
  have hg (z : ℂ) : HasDerivAt g (deriv M z / M z - c * z) z := by
    convert (hh z).sub ((hasDerivAt_pow 2 z).const_mul (c / 2 : ℂ)) using 1
    ring
  have hgd : Differentiable ℂ g := fun z => (hg z).differentiableAt
  have hodd (z : ℂ) : g (-z) = -g z := by
    have hd (z : ℂ) : HasDerivAt (fun z => g z + g (-z)) 0 z := by
      refine ((hg z).add ((hg (-z)).comp z (hasDerivAt_neg z))).congr_deriv ?_
      have h1 := (hM z).hasDerivAt.mul ((hM (-z)).hasDerivAt.comp z (hasDerivAt_neg z))
      have h2 := ((hasDerivAt_pow 2 z).const_mul (c : ℂ)).cexp
      have h3 := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall hs))
      rw [← hs z] at h3
      field_simp [hne z, hne (-z)]
      simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h3
      linear_combination h3
    have := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) z 0
    simp only [neg_zero, g, hh0] at this ⊢
    linear_combination this
  let B := c + K + 1
  have hB : 0 < B := by positivity
  have hre (z : ℂ) : (h z).re ≤ B * (1 + ‖z‖ ^ 2) := by
    have h1 := hb z
    rw [hexp, norm_exp, Real.exp_le_exp] at h1
    have h2 := abs_re_le_norm z
    have h3 : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs]
      gcongr
    have h4 : |z.re| ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
    have h5 := mul_le_mul_of_nonneg_left h3 hc
    have h6 := mul_le_mul_of_nonneg_left h4 hK
    have h7 : 0 ≤ ‖z‖ ^ 2 := by positivity
    simp only [B]
    linarith
  have hbound (z : ℂ) : ‖h z‖ ≤ 10 * B * (1 + ‖z‖) ^ 2 := by
    have hz := norm_nonneg z
    have hR : 0 < 2 * (1 + ‖z‖) := by positivity
    have h1 := borelCaratheodory_zero (z := z) (f := h) (R := 2 * (1 + ‖z‖))
      (M := B * (1 + (2 * (1 + ‖z‖)) ^ 2)) (by positivity)
      (fun z _ => (hh z).differentiableAt.differentiableWithinAt) (fun w hw => (hre w).trans (by
        have : ‖w‖ ≤ 2 * (1 + ‖z‖) := (mem_ball_zero_iff.mp hw).le
        gcongr)) hR (mem_ball_zero_iff.mpr (by linarith)) hh0
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have h2 : 1 + (2 * (1 + ‖z‖)) ^ 2 ≤ 5 * (1 + ‖z‖) ^ 2 := by nlinarith
    calc _ ≤ 2 * (B * (5 * (1 + ‖z‖) ^ 2)) * (2 * (1 + ‖z‖) - ‖z‖) := by
          gcongr
          linarith
      _ = _ := by ring
  let E := 10 * B + c
  have hE : 0 ≤ E := by positivity
  have hgb (z : ℂ) : ‖g z‖ ≤ E * (1 + ‖z‖) ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(c / 2 * z ^ 2 : ℂ)‖ ≤ c * (1 + ‖z‖) ^ 2 := by
      rw [norm_mul, norm_div, norm_pow, norm_real, Real.norm_of_nonneg hc, RCLike.norm_ofNat]
      have hz := norm_nonneg z
      have : ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := by gcongr; linarith
      nlinarith [mul_le_mul_of_nonneg_left this hc, mul_nonneg hc (sq_nonneg ‖z‖)]
    simp only [E]
    linarith [hbound z]
  have hgd' : Differentiable ℂ (deriv g) := fun z => (hgd.analyticAt z).deriv.differentiableAt
  have hgd2 : Differentiable ℂ (deriv (deriv g)) :=
    fun z => (hgd'.analyticAt z).deriv.differentiableAt
  have h2 (w : ℂ) : ‖deriv (deriv g) w‖ ≤ 8 * E := by
    have hw := norm_nonneg w
    have h1 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := w) (R := 1 + ‖w‖) 2
      (by positivity) hgd.diffContOnCl (C := E * (2 * (1 + ‖w‖)) ^ 2) (fun z hz => by
        refine (hgb z).trans ?_
        have h3 : ‖z‖ ≤ 1 + ‖w‖ + ‖w‖ := by
          rw [← mem_sphere_iff_norm.mp hz]
          simpa using norm_add_le (z - w) w
        have := norm_nonneg z
        gcongr
        linarith)
    rw [show iteratedDeriv 2 g = deriv (deriv g) by rw [iteratedDeriv_succ, iteratedDeriv_one]] at h1
    refine h1.trans (le_of_eq ?_)
    have : (1 + ‖w‖) ≠ 0 := by positivity
    norm_num [Nat.factorial]
    field_simp
    ring
  have heven (z : ℂ) : deriv g (-z) = deriv g z := by
    have h3 := (hgd (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
    have h4 := (hgd z).hasDerivAt.neg.congr_of_eventuallyEq (Eventually.of_forall hodd)
    have h5 := h3.unique h4
    linear_combination -h5
  have hzero : deriv (deriv g) 0 = 0 := by
    have h3 := (hgd' (-0)).hasDerivAt.comp 0 (hasDerivAt_neg 0)
    have h4 := (hgd' 0).hasDerivAt.congr_of_eventuallyEq (Eventually.of_forall heven)
    have h5 := h3.unique h4
    rw [neg_zero] at h5
    linear_combination -h5 / 2
  have hconst (z : ℂ) : deriv g z = deriv g 0 := is_const_of_deriv_eq_zero hgd' (fun w =>
    (hgd2.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr
      ⟨8 * E, by rintro _ ⟨x, rfl⟩; exact h2 x⟩) w 0).trans hzero) z 0
  have hL : deriv g 0 = deriv M 0 := by rw [(hg 0).deriv, h0]; simp
  have hlin : g z = deriv M 0 * z := by
    have hd (z : ℂ) : HasDerivAt (fun z => g z - deriv M 0 * z) 0 z := by
      refine ((hgd z).hasDerivAt.sub ((hasDerivAt_id z).const_mul (deriv M 0))).congr_deriv ?_
      rw [hconst, hL]
      ring
    have := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) z 0
    simp only [g, hh0] at this ⊢
    linear_combination this
  rw [hexp, ← hlin]
  simp only [g]
  congr 1
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
