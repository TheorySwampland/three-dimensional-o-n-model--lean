module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Sphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The stability of the conditional mean at one pendant, uniform in the lattice spin
and in fields and anisotropies up to one: every bounded reading differs from its value at
zero field and anisotropy by at most a constant times their sum,
research/critical-state/work/moderate.md, section 1, item 6. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {a b : Fin N} {s h : ℝ}

theorem planar_nonneg (a b : Fin N) (t : Spin N) : 0 ≤ planar a b t :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem planar_le_one (hab : a ≠ b) (t : Spin N) : planar a b t ≤ 1 := by
  rw [planar_eq hab]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem abs_inner_le_one (u t : Spin N) : |⟪u.val, t.val⟫_ℝ| ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul]

/-- The field and the anisotropy change the potential by at most their sum. -/
theorem abs_pull_sub_le (hab : a ≠ b) (hs : 0 ≤ s) (hh : 0 ≤ h) (u t : Spin N) :
    |pull a b s h u t - pull a b 0 0 u t| ≤ h + s := by
  have h1 : pull a b s h u t - pull a b 0 0 u t = h * t.val a + s * planar a b t := by
    simp only [pull]
    ring
  rw [h1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hh]
    exact mul_le_of_le_one_right hh (abs_coordinate_le t a)
  · rw [abs_mul, abs_of_nonneg hs, abs_of_nonneg (planar_nonneg a b t)]
    exact mul_le_of_le_one_right hs (planar_le_one hab t)

theorem abs_exp_sub_one_le {x r : ℝ} (hx : |x| ≤ r) : |Real.exp x - 1| ≤ r * Real.exp r := by
  have h1 : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith only [Real.one_le_exp h0])]
      have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      linarith only [h2]
    · rw [abs_of_nonpos h0, abs_of_nonpos (by linarith only [Real.exp_le_one_iff.mpr h0])]
      have h2 := mul_le_mul_of_nonneg_left (Real.one_le_exp (neg_nonneg.mpr h0))
        (neg_nonneg.mpr h0)
      linarith only [h2, Real.add_one_le_exp x]
  refine h1.trans (mul_le_mul hx (Real.exp_le_exp.mpr hx) (Real.exp_pos _).le
    ((abs_nonneg x).trans hx))

/-- The stability of a bounded reading in the field and the anisotropy. -/
theorem abs_leaf_sub_le (hab : a ≠ b) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    {f : Spin N → ℝ} (hf : Continuous f) (h1 : ∀ t, |f t| ≤ 1) (u : Spin N) :
    |leaf a b s h f u - leaf a b 0 0 f u| ≤ 2 * Real.exp 4 * (h + s) := by
  let m := leaf a b 0 0 f u
  let w (t : Spin N) := Real.exp (pull a b 0 0 u t)
  let d (t : Spin N) := pull a b s h u t - pull a b 0 0 u t
  have cw : Continuous w := continuous_weight a b 0 0 u
  have cv := continuous_weight a b s h u
  have hv (t : Spin N) : Real.exp (pull a b s h u t) = w t * Real.exp (d t) := by
    rw [← Real.exp_add, add_sub_cancel]
  have hd (t : Spin N) : |d t| ≤ h + s := abs_pull_sub_le hab hs hh u t
  have hr : 0 ≤ h + s := add_nonneg hh hs
  have hZ : 0 < ∫ t, w t ∂sphereLaw N := weight_pos a b 0 0 u
  have hY : 0 < ∫ t, Real.exp (pull a b s h u t) ∂sphereLaw N := weight_pos a b s h u
  have hm : |m| ≤ 1 := by
    change |(∫ t, f t * w t ∂sphereLaw N) / ∫ t, w t ∂sphereLaw N| ≤ 1
    rw [abs_div, abs_of_pos hZ, div_le_one hZ]
    refine abs_integral_le_integral_abs.trans (integral_mono (sphere_integrable (hf.mul cw).abs)
      (sphere_integrable cw) fun t => ?_)
    change |f t * w t| ≤ w t
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (h1 t)
  have h0 : ∫ t, (f t - m) * w t ∂sphereLaw N = 0 := by
    have : m * ∫ t, w t ∂sphereLaw N = ∫ t, f t * w t ∂sphereLaw N := div_mul_cancel₀ _ hZ.ne'
    simp only [sub_mul]
    rw [integral_sub (f := fun t => f t * w t) (g := fun t => m * w t)
      (sphere_integrable (hf.mul cw)) (sphere_integrable (continuous_const.mul cw)),
      integral_const_mul, this, sub_self]
  have h2 : (leaf a b s h f u - m) * ∫ t, Real.exp (pull a b s h u t) ∂sphereLaw N =
      ∫ t, (f t - m) * (Real.exp (pull a b s h u t) - w t) ∂sphereLaw N := by
    simp only [mul_sub]
    rw [integral_sub (f := fun t => (f t - m) * Real.exp (pull a b s h u t))
      (g := fun t => (f t - m) * w t) (sphere_integrable ((hf.sub continuous_const).mul cv))
      (sphere_integrable ((hf.sub continuous_const).mul cw)), h0, sub_zero, sub_mul, leaf,
      div_mul_cancel₀ _ hY.ne', ← integral_const_mul,
      ← integral_sub (f := fun t => f t * Real.exp (pull a b s h u t))
        (g := fun t => m * Real.exp (pull a b s h u t))
        (sphere_integrable (hf.mul cv)) (sphere_integrable (continuous_const.mul cv))]
    exact integral_congr_ae (ae_of_all _ fun t => (sub_mul _ _ _).symm)
  have h3 (t : Spin N) : |(f t - m) * (Real.exp (pull a b s h u t) - w t)| ≤
      2 * ((h + s) * Real.exp (h + s)) * w t := by
    have h4 : |f t - m| ≤ 2 := (abs_sub _ _).trans (by linarith only [h1 t, hm])
    have h5 : |Real.exp (pull a b s h u t) - w t| ≤ (h + s) * Real.exp (h + s) * w t := by
      have : Real.exp (pull a b s h u t) - w t = (Real.exp (d t) - 1) * w t := by
        rw [hv]
        ring
      rw [this, abs_mul, abs_of_pos (Real.exp_pos _ : 0 < w t)]
      exact mul_le_mul_of_nonneg_right (abs_exp_sub_one_le (hd t)) (Real.exp_pos _).le
    rw [abs_mul]
    exact (mul_le_mul h4 h5 (abs_nonneg _) zero_le_two).trans_eq (by ring)
  have h4 : |∫ t, (f t - m) * (Real.exp (pull a b s h u t) - w t) ∂sphereLaw N| ≤
      2 * ((h + s) * Real.exp (h + s)) * ∫ t, w t ∂sphereLaw N := by
    rw [← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono
      (sphere_integrable ((hf.sub continuous_const).mul (cv.sub cw)).abs)
      (sphere_integrable (continuous_const.mul cw)) h3)
  have h5 : ∫ t, w t ∂sphereLaw N ≤
      Real.exp (h + s) * ∫ t, Real.exp (pull a b s h u t) ∂sphereLaw N := by
    rw [← integral_const_mul]
    refine integral_mono (sphere_integrable cw) (sphere_integrable (continuous_const.mul cv))
      fun t => ?_
    change Real.exp _ ≤ Real.exp _ * Real.exp _
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith only [(abs_le.mp (hd t)).1]
  rw [← h2, abs_mul, abs_of_pos hY] at h4
  have h6 : Real.exp (h + s) * Real.exp (h + s) ≤ Real.exp 4 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hs1, hh1])
  refine le_of_mul_le_mul_right (h4.trans ?_) hY
  have h7 := mul_le_mul_of_nonneg_left h5
    (mul_nonneg zero_le_two (mul_nonneg hr (Real.exp_pos (h + s)).le))
  refine h7.trans ?_
  have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg (mul_nonneg zero_le_two hr) hY.le)
  linarith only [h8]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
