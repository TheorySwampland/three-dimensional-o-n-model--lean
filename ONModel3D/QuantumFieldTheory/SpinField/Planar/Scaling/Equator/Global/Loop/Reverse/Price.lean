module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Convert the signed radial work to the inverse comparison. The linear
displacement absorbs the logarithmic price of the angular reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Real

private theorem logarithm {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4) :
    b * (1 + |log b|) ≤ 4 * √b := by
  have hu : b ≤ 1 := by linarith only [hb']
  have hp := sqrt_pos.mpr hb
  have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
  rw [log_inv,log_sqrt hb.le,mul_sub,mul_inv_cancel₀ hp.ne',mul_one] at ht
  rw [abs_of_nonpos (log_nonpos hb.le hu)]
  have hv := mul_le_mul_of_nonneg_left ht hp.le
  rw [← mul_assoc (√b) (√b),mul_self_sqrt hb.le] at hv
  linarith only [hv,hb,hp,sq_sqrt hb.le]

theorem price {b v l c x f j g C G J D P : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (hb' : b ≤ 1/4) (hv : 0 < v) (hl : 0 < l) (hl' : l ≤ b)
    (hc : |c| ≤ 2*b) (hp : π*l ≤ n*v) (hp' : n*v-π*l ≤ (n*v)*(2*b))
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hJ : 0 ≤ J) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hx : |x| ≤ G*(1+|log b|)) (hj : |j| ≤ C*l*(J*√b))
    (hg : |g-l*x| ≤ D*l*(|c|+l)*(G*(1+|log b|)))
    (h : j+π*g ≤ n*v*f+n*v*(P*b^3)) :
    x-f ≤ (P + C*J + 4*(2+3*D)*G)*√b := by
  let A := (n:ℝ)*v
  have hA : 0 < A := by unfold A; positivity
  have hA' : l ≤ A := (le_mul_of_one_le_left hl.le
    (by linarith only [pi_gt_three] : (1:ℝ) ≤ π)).trans hp
  have hu : b ≤ 1 := by linarith only [hb']
  have he : b^3 ≤ √b := (pow_le_of_le_one hb.le hu (by norm_num : 3 ≠ 0)).trans
    (le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_left hu hb.le]))
  have hf := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hP) hA.le
  have hr : -j ≤ C * A * (J * √b) :=
    (neg_le_abs _).trans (hj.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA' hC) (by positivity)))
  let X := G * (1+|log b|)
  have hX : 0 ≤ X := by unfold X; positivity
  have ht : (A-π*l)*x ≤ A*(2*b)*X :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) (sub_nonneg.mpr hp)).trans
      (mul_le_mul_of_nonneg_right hp' hX)
  have hq : π*(l*x-g) ≤ D*A*(3*b)*X := by
    rw [← neg_sub g]
    have ha := mul_le_mul hp (by linarith only [hc,hl'] : |c|+l ≤ 3*b)
      (by positivity) hA.le
    refine (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hg) pi_pos.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hD) hX]
  have hh := mul_le_mul_of_nonneg_left (logarithm hb hb')
    (show 0 ≤ A * (2+3*D) * G by positivity)
  apply le_of_mul_le_mul_left _ hA
  unfold X at ht hq
  unfold A at *
  linarith only [h,hf,hr,ht,hq,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
