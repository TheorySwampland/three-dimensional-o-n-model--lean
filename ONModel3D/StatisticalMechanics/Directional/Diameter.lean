module

public import ONModel3D.StatisticalMechanics.Directional.Fiber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Replacing each spin by one of the two endpoints above a common
projected point, ising-ii/random.md, lines 75–86. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open scoped InnerProductSpace

variable {N : ℕ+} {δ : ℝ} {e f s t x x' y y' : Spin N}

private theorem near_endpoint (hd : 0 < δ) (hd1 : δ ≤ 1)
    (h : ‖foot e x - foot e s‖ ≤ δ) :
    ∃ a : ℝ, |a| = height e s ∧ ‖x.val - a • e.val - foot e s‖ ≤ 3 * Real.sqrt δ := by
  obtain ⟨a, ha, he⟩ : ∃ a : ℝ, |a| = height e s ∧
      |a - ⟪e.val, x.val⟫_ℝ| = |height e s - height e x| := by
    rcases le_total 0 ⟪e.val, x.val⟫_ℝ with hp | hn
    · exact ⟨height e s, abs_of_nonneg (height_nonneg _ _),
        by rw [show height e x = _ from abs_of_nonneg hp]⟩
    · refine ⟨-height e s, by rw [abs_neg, abs_of_nonneg (height_nonneg _ _)], ?_⟩
      rw [show height e x = _ from abs_of_nonpos hn, sub_neg_eq_add, ← neg_add', abs_neg]
  refine ⟨a, ha, ?_⟩
  have ha' : ‖x.val - a • e.val - foot e x‖ ≤ Real.sqrt (2*δ) := by
    rw [foot, sub_sub_sub_cancel_left, ← sub_smul, norm_smul, Real.norm_eq_abs,
      norm_eq_of_mem_sphere, mul_one, abs_sub_comm, he, abs_sub_comm]
    exact height_sub_le h
  have hb : Real.sqrt (2*δ) ≤ 2 * Real.sqrt δ := by
    apply le_of_sq_le_sq _ (mul_nonneg zero_le_two (Real.sqrt_nonneg δ))
    rw [Real.sq_sqrt (mul_nonneg zero_le_two hd.le), mul_pow, Real.sq_sqrt hd.le]
    linarith
  rw [← dist_eq_norm]
  refine (dist_triangle _ (foot e x) _).trans ?_
  rw [dist_eq_norm, dist_eq_norm]
  linarith only [ha', h, hb, Real.le_sqrt_self_iff.mpr hd1]

private theorem near_axis (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hx : ‖foot e x - foot e s‖ ≤ δ) (hx' : ‖foot e x' - foot e s‖ ≤ δ) :
    ∃ a : ℝ, |a| ≤ 2 * height e s ∧ ‖(x.val-x'.val) - a • e.val‖ ≤ 6 * Real.sqrt δ := by
  obtain ⟨a, ha, hu⟩ := near_endpoint hd hd1 hx
  obtain ⟨b, hb, hv⟩ := near_endpoint hd hd1 hx'
  refine ⟨a-b, (abs_sub _ _).trans_eq (by rw [ha, hb, two_mul]), ?_⟩
  rw [sub_smul, sub_sub_sub_comm, ← dist_eq_norm]
  refine (dist_triangle_right _ _ (foot e s)).trans ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact (add_le_add hu hv).trans_eq (by ring)

theorem diameter_le (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hx : ‖foot e x - foot e s‖ ≤ δ) (hx' : ‖foot e x' - foot e s‖ ≤ δ)
    (hy : ‖foot f y - foot f t‖ ≤ δ) (hy' : ‖foot f y' - foot f t‖ ≤ δ) :
    |⟪x.val-x'.val, y.val-y'.val⟫_ℝ| / 4 ≤
      height e s * height f t * |⟪e.val, f.val⟫_ℝ| + 8 * Real.sqrt δ := by
  obtain ⟨a, ha, hu⟩ := near_axis hd hd1 hx hx'
  obtain ⟨b, hb, hv⟩ := near_axis hd hd1 hy hy'
  have he : ‖a • e.val‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one]
    exact ha.trans (mul_le_of_le_one_right zero_le_two (height_le _ _))
  have hf : ‖y.val-y'.val‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by simp [one_add_one_eq_two])
  have h₁ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hu hf (norm_nonneg _) (by positivity))
  have h₂ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul he hv (norm_nonneg _) zero_le_two)
  rw [inner_sub_left] at h₁
  rw [inner_sub_right] at h₂
  have h₃ : |⟪a • e.val, b • f.val⟫_ℝ| ≤
      (2 * height e s) * (2 * height f t) * |⟪e.val, f.val⟫_ℝ| := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)) (abs_nonneg _)
  have h₄ := (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  have h₅ := (abs_sub_le _ _ 0).trans (add_le_add h₄ le_rfl)
  simp only [sub_zero] at h₅
  linarith only [h₅, h₃, Real.sqrt_nonneg δ]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
