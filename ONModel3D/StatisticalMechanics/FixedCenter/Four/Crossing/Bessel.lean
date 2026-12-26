module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing.Basic

/-! A fourfold change to a single interior bond costs at most a
factor of four per terminal arrow in the normalized Bessel weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing

open MeasureTheory Finset PhaseDiagram
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {V E : Type} {S : Finset (Side E)} {B z : ℝ}
  {k c k' c' : Side E → ℝ}

open Bessel (I psi)
open Likelihood (logRatio row)

theorem derivative (j : ℕ) (x : ℝ) :
    HasDerivAt (fun r => logRatio j (Real.exp r))
      (psi (Real.exp x) j - psi (Real.exp x) 0) x := by
  have h := (Likelihood.derivative (Real.exp_pos x) j).comp x (Real.hasDerivAt_exp x)
  rw [← sub_div, div_mul_cancel₀ _ (Real.exp_pos x).ne'] at h
  exact h

theorem variation (j : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |logRatio j x - logRatio j y| ≤ (j:ℝ) * |Real.log x - Real.log y| := by
  have hd (r : ℝ) (_ : r ∈ (Set.univ : Set ℝ)) :=
    (derivative j r).hasDerivWithinAt (s := Set.univ)
  have hu (r : ℝ) (_ : r ∈ (Set.univ : Set ℝ)) :
      ‖psi (Real.exp r) j - psi (Real.exp r) 0‖ ≤ (j:ℝ) := by
    have hm := Bessel.psi_mono (Real.exp_pos r) (Nat.zero_le j)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm)]
    simpa only [Nat.cast_zero, sub_zero] using Bessel.psi_diff (Real.exp_pos r) (Nat.zero_le j)
  simpa only [Real.exp_log hx, Real.exp_log hy, Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hd hu
      (Set.mem_univ (Real.log y)) (Set.mem_univ (Real.log x))

theorem ratio_le (j : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ 4 * y ∧ y ≤ 4 * x) :
    I x j / I x 0 ≤ Real.exp ((j:ℝ) * Real.log 4) * (I y j / I y 0) := by
  have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rcases hx.eq_or_lt with he | hp
  · have he' : x = y := by linarith only [he, hy, h.2]
    rw [he']
    exact le_mul_of_one_le_left (div_nonneg (Bessel.I_nonneg hy _) (Bessel.I_nonneg hy _))
      (Real.one_le_exp (by positivity))
  have hq : 0 < y := by linarith only [hp, h.1]
  have hm := Real.log_le_log hp h.1
  have hn := Real.log_le_log hq h.2
  rw [Real.log_mul (by norm_num) hq.ne'] at hm
  rw [Real.log_mul (by norm_num) hp.ne'] at hn
  rw [← Likelihood.exp_logRatio hp, ← Likelihood.exp_logRatio hq, ← Real.exp_add,
    Real.exp_le_exp, ← sub_le_iff_le_add]
  refine (le_abs_self _).trans ((variation j hp hq).trans ?_)
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (Nat.cast_nonneg _)

theorem row_le (hc : 0 ≤ c) (hc' : 0 ≤ c') (n : Flow (Side E)) (i : Side E)
    (h : c i ≤ 4 * c' i ∧ c' i ≤ 4 * c i) :
    row (step c) n i ≤ Real.exp ((Arrow.total n i : ℝ) * Real.log 4) * row (step c') n i := by
  have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  simp only [row, Fintype.prod_unique, step]
  refine (ratio_le _ (hc i) (hc' i) h).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Net.order_le_total n i) hl))
      (div_nonneg (Bessel.I_nonneg (hc' i) _) (Bessel.I_nonneg (hc' i) _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing
end
