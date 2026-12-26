module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Point
import Mathlib.Tactic.Positivity

/-! Apply Young's inequality to the two ordinary differences and the two
retained gradients. The removed parts use the uniform velocity bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open Set Real
open Angular (Sp Sq slope)

namespace Frame

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Frame V E)
  {x y : V → ℝ} {k h : ℝ}

theorem scores_le (x y : V → ℝ) (i : V) :
    Sp G.u G.v G.J G.t G.d x i - Sq G.u G.v G.J G.t G.d y i ≤
      G.change x y i + G.change (G.d-y) (G.d-x) i +
        G.kept x i + G.kept (G.d-y) i + G.lost x i + G.lost (G.d-y) i := by
  unfold Sp Sq change lost Slope.gain
  linarith only [le_abs_self (slope G.u G.v G.J 0 x i - slope G.u G.v G.J 0 y i),
    le_abs_self (slope G.u G.v G.J 0 (G.d-y) i - slope G.u G.v G.J 0 (G.d-x) i)]

theorem pairing (hk : 1 ≤ k) (hx : x ∈ Icc 0 G.d) (hy : y ∈ Icc 0 G.d) (hxy : y ≤ x)
    (i : V) {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 2) :
    v * (Sp G.u G.v G.J G.t G.d x i - Sq G.u G.v G.J G.t G.d y i) ≤
      8 * G.C * k * v ^ 2 + G.price k x i + G.price k (G.d-y) i := by
  obtain ⟨h1,h2⟩ := G.keep hx i
  obtain ⟨h3,h4⟩ := G.keep (G.flip_mem hy) i
  have h5 := young G.hl G.hu hk hv hu (G.change_nonneg x y i)
  have h6 := young G.hl G.hu hk hv hu (G.change_nonneg (G.d-y) (G.d-x) i)
  have hp := one_pos.trans_le hk
  have h7 := mul_le_mul_of_nonneg_left (G.ordinary_pair hx hy hxy i)
    (show 0 ≤ 2 * k ^ (1-G.ℓ) by positivity)
  have h8 := mul_le_mul_of_nonneg_right
    (show 4 ≤ 8 * G.C by linarith only [G.bound.ge]) (show 0 ≤ k * v ^ 2 by positivity)
  refine (mul_le_mul_of_nonneg_left (G.scores_le x y i) hv).trans ?_
  unfold price piece
  linarith only [h5, h6, h7, h8, young G.hl G.hu hk hv hu h1, young G.hl G.hu hk hv hu h3,
    mul_le_mul_of_nonneg_right hu h2, mul_le_mul_of_nonneg_right hu h4]

theorem slopeBound (hk : 1 ≤ k) (hh : h ≤ 1) :
    Heat.SlopeBound G.d (Sp G.u G.v G.J G.t G.d) (Sq G.u G.v G.J G.t G.d) (2*h)
      (8 * G.C * k) (G.endpoint k) (fun y => G.endpoint k (G.d-y)) where
  nonneg := mul_nonneg (mul_nonneg (by norm_num) G.bound.pos.le) (zero_le_one.trans hk)
  left := (G.endpoint_cont k).continuousOn
  right := ((G.endpoint_cont k).comp (continuous_const.sub continuous_id)).continuousOn
  bound x hx y hy hxy v hv := by
    rw [endpoint, endpoint, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => G.pairing hk hx hy hxy i (hv.1 i)
      ((hv.2 i).trans (by change 2*h ≤ 2; linarith))

end Frame

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
