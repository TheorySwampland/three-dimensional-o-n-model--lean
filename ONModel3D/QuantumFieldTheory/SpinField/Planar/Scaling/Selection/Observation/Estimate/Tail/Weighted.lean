module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Test
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A physical truncation error of first order in the inverse radius
is preserved by the centered stencil. The estimate is uniform even
when the mesh is much smaller than the inverse radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail

open Critical QFTInfra.Foundation OrderedPhase.Wick

variable (p : RealTest) (i : Fin 3)

theorem weighted (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, (1 + ‖x‖) ^ k * ‖p x‖ ≤ B := by
  refine ⟨2 ^ k * ((Finset.Iic (k, 0)).sup fun m =>
    SchwartzMap.seminorm ℝ m.1 m.2) p, mul_nonneg (by positivity) (apply_nonneg _ _), fun x => ?_⟩
  simpa only [norm_iteratedFDeriv_zero] using
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
      le_rfl le_rfl p x

theorem weighted_diff :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : Spacing) x, (1 + ‖x‖) ^ 4 * ‖(truncate s p - p) x‖ ≤ B * s.val := by
  obtain ⟨K, hK, hk⟩ := weighted p 5
  obtain ⟨M, hM, hm⟩ := mask_lipschitz
  refine ⟨M * K, by positivity, fun s x => ?_⟩
  have hs : 0 < s.val := s.property
  have h1 : ‖plateau (s.val • x) - 1‖ ≤ M * s.val * (1 + ‖x‖) := by
    have h := hm s x 0
    rw [smul_zero, plateau_one (x := 0) (by simp), sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  rw [sub_apply, truncate_apply, ← sub_one_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    (by positivity)).trans ?_
  exact (show _ = M * ((1 + ‖x‖) ^ 5 * ‖p x‖) * s.val by ring).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk x) hM.le) hs.le)

theorem truncate_error : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : Spacing, testSize (truncate s p - p) ≤ B * s.val := by
  obtain ⟨B, hB, h⟩ := weighted_diff p
  exact ⟨B, hB, fun s => size_bound (mul_nonneg hB s.property.le) (h s)⟩

theorem axis_mask (s : Spacing) (x : Point 2) :
    axisDerivative i (Dilation.probe s plateau) x = s.val * axisDerivative i plateau (s.val • x) := by
  let T := Dilation.space s
  let e : Point 2 := Pi.single i 1
  change fderiv ℝ (⇑plateau ∘ T) x e = s.val * fderiv ℝ plateau (T x) e
  rw [T.comp_right_fderiv]
  change fderiv ℝ plateau (T x) (s.val • e) = _
  rw [map_smul, smul_eq_mul]

theorem weighted_axis :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : Spacing) x,
      (1 + ‖x‖) ^ 4 * ‖axisDerivative i (truncate s p - p) x‖ ≤ B * s.val := by
  obtain ⟨K, hK, hk⟩ := weighted p 4
  obtain ⟨M, hM, hm⟩ := weighted_diff (axisDerivative i p)
  let D := SchwartzMap.seminorm ℝ 0 0 (axisDerivative i plateau)
  have hD : 0 ≤ D := apply_nonneg _ _
  refine ⟨D * K + M, by positivity, fun s x => ?_⟩
  have hs : 0 < s.val := s.property
  have he : axisDerivative i (truncate s p - p) x =
      s.val * axisDerivative i plateau (s.val • x) * p x + (truncate s (axisDerivative i p) -
        axisDerivative i p) x := by
    rw [map_sub, sub_apply, truncate, axisDerivative_testMul, add_apply, testMul_apply,
      axis_mask, add_sub_assoc]
    rfl
  rw [he, add_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (hm s x)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hs.le]
  calc
    _ = ‖axisDerivative i plateau (s.val • x)‖ * ((1 + ‖x‖) ^ 4 * ‖p x‖) * s.val := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (SchwartzMap.norm_le_seminorm ℝ _ _) (hk x) (by positivity) hD) hs.le

private theorem slope (a : Spacing) (x : Point 2) :
    ∃ y : Point 2, ‖x - y‖ ≤ a.val ∧ central a i p x = axisDerivative i p y := by
  let e : Point 2 := Pi.single i 1
  let F (t : ℝ) := p (x + t • e)
  let G (t : ℝ) := axisDerivative i p (x + t • e)
  have hd (t) : HasDerivAt F (G t) t := by
    have he : HasDerivAt (fun u : ℝ => x + u • e) e t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_add x
    exact p.differentiableAt.hasFDerivAt.comp_hasDerivAt t he
  have ha : 0 < a.val := a.property
  obtain ⟨c, hc, hv⟩ := exists_hasDerivAt_eq_slope F G (neg_lt_self ha)
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn (fun t _ => hd t)
  refine ⟨x + c • e, ?_, ?_⟩
  · rw [show x - (x + c • e) = -(c • e) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
      show ‖e‖ = 1 by rw [show e = Pi.single i 1 from rfl, Pi.norm_single, norm_one], mul_one]
    exact (abs_lt.mpr hc).le
  · change central a i p x = G c
    rw [hv, central, smul_apply, smul_eq_mul, sub_apply, shift_apply, shift_apply,
      sub_neg_eq_add, ← two_mul, div_eq_inv_mul]

theorem central_size {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y, (1 + ‖y‖) ^ 4 * ‖axisDerivative i p y‖ ≤ B)
    (a : Spacing) (ha : a.val ≤ 1) : testSize (central a i p) ≤ 2 ^ 4 * B := by
  apply size_bound (by positivity)
  intro x
  obtain ⟨y, hy, he⟩ := slope p i a x
  have hxy : 1 + ‖x‖ ≤ 2 * (1 + ‖y‖) := by
    linarith only [norm_sub_norm_le x y, hy, ha, norm_nonneg y]
  rw [he]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hxy 4)
    (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h y) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
