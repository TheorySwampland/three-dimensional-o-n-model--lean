module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Trial
import Mathlib.Tactic

/-! Transfer from a diagonal anchor by the truncated logarithmic difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}
variable (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j) (hc : ∀ i, 0 ≤ c i)

include hs hA hc

theorem m_le_level {x : I → ℝ} (hx : ∀ i, |x i| ≤ 1) {t : ℝ} (ht : 0 < t) (i k : I) :
    m A c x k ≤ Real.exp t * m A c x i + Real.exp (-t) +
      t⁻¹ * |level A c (2 * t) i x - level A c (2 * t) k x| := by
  rcases le_total t |level A c (2 * t) i x - level A c (2 * t) k x| with hl | hl
  · refine ((le_abs_self _).trans ((abs_m_le hs x k).trans (hx k))).trans ?_
    exact le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (Real.exp_pos _).le
      (m_nonneg hs hA hc x i)) (Real.exp_pos _).le) ((one_le_inv_mul₀ ht).mpr hl)
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (inv_nonneg.mpr ht.le) (abs_nonneg _))
  let a := max (m A c x i) (Real.exp (-(2 * t)))
  let b := max (m A c x k) (Real.exp (-(2 * t)))
  have ha : 0 < a := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hb : 0 < b := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  change |-Real.log a - -Real.log b| ≤ t at hl
  have hu : Real.log b ≤ t + Real.log a := by linarith [le_of_abs_le hl]
  have hv := Real.exp_le_exp.mpr hu
  rw [Real.exp_log hb, Real.exp_add, Real.exp_log ha] at hv
  refine (le_max_left _ _).trans (hv.trans ?_)
  have he : Real.exp (-t) = Real.exp t * Real.exp (-(2*t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, ← mul_add]
  exact mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (Real.exp_pos _).le)
    (le_add_of_nonneg_left (m_nonneg hs hA hc x i))) (Real.exp_pos _).le

theorem M_le_level {x : I → ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {t : ℝ} (ht : 0 < t) (i k : I)
    {j : I} (hj : 0 < first A c j x) :
    M A c x k j / m A c x j ≤
      Real.exp t * (M A c x i j / m A c x j) + Real.exp (-t) +
        t⁻¹ * trial A c x j (fun y => |level A c (2*t) i y - level A c (2*t) k y|) := by
  have hi := continuous_m (A := A) (c := c) i
  have hℓ : Continuous fun y => |level A c (2*t) i y - level A c (2*t) k y| :=
    ((continuous_level _ i).sub (continuous_level _ k)).abs
  have h1 : Continuous fun y => Real.exp t * m A c y i := continuous_const.mul hi
  have h2 : Continuous fun y => Real.exp t * m A c y i + Real.exp (-t) := h1.add continuous_const
  have h3 : Continuous fun y => t⁻¹ * |level A c (2*t) i y - level A c (2*t) k y| :=
    continuous_const.mul hℓ
  have h4 := trial_mono hA hc hx hj.le (continuous_m k) (h2.fun_add h3) (fun y hy h =>
    m_le_level hs hA hc (x := y) (fun a => by rw [abs_of_nonneg (hy a)]; exact h a |>.trans (hx' a))
      ht i k)
  rw [trial_m hs, trial_add h2 h3, trial_add h1 continuous_const, trial_const hs hj.ne',
    trial_const_mul _ hi, trial_m hs, trial_const_mul _ hℓ] at h4
  exact h4

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
