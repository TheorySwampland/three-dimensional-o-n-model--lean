module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Cut

/-! The upper tail of the weak count uses the ultra-log-concavity
estimate. The lower tail of the strong count only needs the conditional
Bessel estimate on the ordinary copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand

open PhaseDiagram Finset
open Five.Angular (Flow atom Z)
open Arrow (total net law avg mean slope scale cov part joint)
open Merge (charge flux half Orientation)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {k c : E} {n : E → ℕ}

def mgf (u v : E → V) (J t : E → ℝ) (e : E) (s : ℝ) : ℝ :=
  avg u v J t (fun m => Real.exp (s * total m e))

theorem mgf_nonneg (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (e : E) (s : ℝ) :
    0 ≤ mgf u v J t e s :=
  Arrow.avg_nonneg u v hJ t fun _ => (Real.exp_pos _).le

theorem mgf_half (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (e : E) :
    mgf u v J t e (1/2) ≤ Real.exp (mean u v J t e) := by
  refine (Ultra.mgf_total hoff hJ t e (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [show (2:ℝ)*(1/2) = 1 by norm_num]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right
    (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) (Arrow.mean_nonneg u v hJ t e)]

theorem mgf_neg_one (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (e : E) :
    mgf u v J t e (-1) ≤ 1 := by
  refine (Arrow.avg_mono hJ (Arrow.moment_exp_total u v hJ t e (-1))
    (Arrow.moment_const u v hJ t 1) ?_).trans_eq (Arrow.avg_const u v hJ t 1)
  exact fun _ => Real.exp_le_one_iff.mpr (by rw [neg_one_mul]; exact neg_nonpos.mpr (Nat.cast_nonneg _))

theorem mgf_neg_le (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (hc : 0 < J c) :
    mgf u v J t c (-1) ≤ Real.exp (1 - J c/2) := by
  unfold mgf
  simp only [neg_one_mul]
  refine (Net.exp_neg_le u v hJ t hc).trans (Real.exp_le_exp.mpr ?_)
  have he : 1 / Real.exp 1 ≤ 1/2 :=
    one_div_le_one_div_of_le zero_lt_two (by linarith only [Real.add_one_le_exp 1])
  linarith only [mul_le_mul_of_nonneg_right he hc.le]

theorem high_tail (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ)
    {r : ℝ} (hsmall : slope u v J t k ≤ r) (hk : J k ≤ r) :
    4 * Real.exp (-4*r) * (mgf u v J t k (1/2) * mgf u v J 0 k (1/2)) ≤
      4 * Real.exp (-r) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mgf_half hoff hJ t k) (mgf_half hoff hJ 0 k)
    (mgf_nonneg u v hJ 0 k _) (Real.exp_pos _).le) (by positivity)).trans ?_
  rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  unfold Arrow.slope at hsmall
  linarith only [hsmall, hk, Arrow.mean_zero_le u v hJ k]

theorem low_tail (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (hc : 0 < J c)
    (hr : 256 ≤ Real.sqrt (J c)) :
    16 * Real.sqrt (J c) * Real.exp (J c/4) * (mgf u v J t c (-1) * mgf u v J 0 c (-1)) ≤
      16 * Real.exp (-Real.sqrt (J c)) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mgf_neg_one u v hJ t c)
    (mgf_neg_le u v hJ 0 hc) (mgf_nonneg u v hJ 0 c _) zero_le_one) (by positivity)).trans ?_
  rw [one_mul, mul_assoc, mul_assoc, ← Real.exp_add]
  have he : Real.sqrt (J c) ≤ Real.exp (Real.sqrt (J c)) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_)
    (by norm_num)
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg (J c)), Real.sq_sqrt hc.le, hr]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand
end
