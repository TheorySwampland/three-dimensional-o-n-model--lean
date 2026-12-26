module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Variation

/-! Comparison on changing the length of a leaf. The two adjacent
strengths are multiplied by the same factor. The other strengths and the
angle bias are kept fixed. This is centerstep/strand.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand

open PhaseDiagram Finset
open Five.Angular (Flow atom Z)
open Arrow (total net law avg mean slope scale cov part joint)
open Merge (charge flux half Orientation)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {k c : E} {n : E → ℕ}

private theorem compare_derivative {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h : ∀ x, |deriv f x| ≤ 4 * f x) (x y : ℝ) :
    f x ≤ Real.exp (4 * |x-y|) * f y := by
  have hd (a z : ℝ) : HasDerivAt (fun t => f t * Real.exp (a * t))
      ((deriv f z + a * f z) * Real.exp (a*z)) z := by
    refine ((hf z).hasDerivAt.mul ((hasDerivAt_id' z).const_mul a).exp).congr_deriv ?_
    ring
  have he (a : ℝ) (hle : f x * Real.exp (a*x) ≤ f y * Real.exp (a*y))
      (ha : a * (y-x) = 4 * |x-y|) :
      f x ≤ Real.exp (4 * |x-y|) * f y := by
    rw [← ha, mul_sub, Real.exp_sub, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _), mul_comm
      (Real.exp _)]
    exact hle
  rcases _root_.le_total x y with hxy | hxy
  · refine he 4 ((monotone_of_hasDerivAt_nonneg (hd 4) (fun z => ?_)) hxy) ?_
    · exact mul_nonneg (by linarith only [(abs_le.mp (h z)).1]) (Real.exp_pos _).le
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  · refine he (-4) ((antitone_of_hasDerivAt_nonpos (hd (-4)) (fun z => ?_)) hxy) ?_
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [(abs_le.mp (h z)).2])
        (Real.exp_pos _).le
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      ring

variable [DecidableEq E]

theorem Link.deriv_mean (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (hc : 0 < J c) (x : ℝ) :
    |deriv (fun z => mean u v (scale J (pair k c) z) t k) x| ≤
      4 * mean u v (scale J (pair k c) x) t k := by
  rw [(Arrow.deriv_mean u v hJ t (pair k c) x k).deriv]
  exact h.cov_pair hoff (Arrow.scale_nonneg hJ _ _) t (mul_pos hc (Real.exp_pos _))

theorem Link.compare (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (hc : 0 < J c) (x y : ℝ) :
    mean u v (scale J (pair k c) x) t k ≤
      Real.exp (4 * |x-y|) * mean u v (scale J (pair k c) y) t k :=
  compare_derivative (fun z => (Arrow.deriv_mean u v hJ t (pair k c) z k).differentiableAt)
    (h.deriv_mean hoff hJ t hc) x y

theorem Link.factor (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (hc : 0 < J c) {s : ℝ} (hs : s ∈ Set.Icc (1/4:ℝ) 4) :
    mean u v (scale J (pair k c) (Real.log s)) t k ≤ 256 * mean u v J t k := by
  have he := h.compare hoff hJ t hc (Real.log s) 0
  rw [sub_zero, Arrow.scale_zero] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (Arrow.mean_nonneg _ _ hJ _ _))
  have hp : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  have hq : Real.exp |Real.log s| ≤ 4 := by
    rcases le_or_gt 0 (Real.log s) with hz | hz
    · rw [abs_of_nonneg hz, Real.exp_log hp]
      exact hs.2
    · rw [abs_of_neg hz, Real.exp_neg, Real.exp_log hp, inv_le_iff_one_le_mul₀ hp]
      linarith only [hs.1]
  rw [show (4:ℝ) = (↑(4:ℕ) : ℝ) by norm_num, Real.exp_natCast_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le hq 4).trans_eq (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand
end
