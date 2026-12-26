module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Current

/-! A lower bound for the clipped current from the first two moments.
A quadratic minorant integrates the same tail estimate as the usual
second-moment argument, without introducing an event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand

open PhaseDiagram Finset
open Five.Angular (Flow atom Z)
open Arrow (total net law avg mean slope scale cov part joint)
open Merge (charge flux half Orientation)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {k c : E} {n : E → ℕ}

private theorem clip_point {x b L : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hL : 0 ≤ L) :
    min L b * (32*L*x - x^2) ≤ (32*L)^2 * min x b := by
  have h₀ := le_min hL hb
  rcases _root_.le_total x b with h | h
  · rw [min_eq_left h]
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) h₀).trans ?_
    refine (mul_le_mul_of_nonneg_right (min_le_left L b) (by positivity : 0 ≤ 32*L*x)).trans ?_
    linarith only [mul_nonneg (sq_nonneg L) hx]
  · rw [min_eq_right h]
    have hu : 32 * L * x - x ^ 2 ≤ (32*L)^2 := by
      linarith only [sq_nonneg (x - 16*L), sq_nonneg L]
    exact (mul_le_mul_of_nonneg_left hu h₀).trans
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans_eq (mul_comm _ _))

private theorem clip_scalar {b L F G H : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hf : 3/4 * L ≤ F) (hg : G ≤ 8 * L^2)
    (hi : min L b * (32*L*F - G) ≤ (32*L)^2 * H) :
    min L b / 64 ≤ H := by
  have hj : 16 * L ^ 2 ≤ 32 * L * F - G := by
    linarith only [hg, mul_le_mul_of_nonneg_left hf hL.le]
  rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hL)]
  linarith only [hi, mul_le_mul_of_nonneg_left hj (le_min hL.le hb)]

theorem clipped_ge (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ)
    (hk : 0 < J k) (hsmall : 4 * J k ≤ slope u v J t k) (hL : 1 ≤ slope u v J t k) (c : E) :
    min (slope u v J t k) (J c) / 64 ≤ avg u v J t (fun m => min (amount k m) (J c)) := by
  let L := slope u v J t k
  have hf := moment_amount u v hJ t k
  have hg := moment_amount_sq u v hJ t k
  have hh := moment_cap u v hJ t k c
  have hp := Arrow.slope_nonneg u v hJ t k
  have hi := Arrow.avg_mono hJ (((hf.const_mul (32*L)).sub hg).const_mul (min L (J c)))
    (hh.const_mul ((32*L)^2)) (fun m => clip_point (amount_nonneg k m) (hJ c) hp)
  rw [Arrow.avg_const_mul, Arrow.avg_sub (hf.const_mul _) hg, Arrow.avg_const_mul,
    Arrow.avg_const_mul] at hi
  exact clip_scalar (hJ c) (zero_lt_one.trans_le hL)
    (by linarith only [amount_ge u v hJ t hk, hsmall])
    (amount_sq_le hoff hJ t (by linarith only [hsmall, hk]) hL) hi

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand
end
