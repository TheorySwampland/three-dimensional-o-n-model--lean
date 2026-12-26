module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Invoice

/-! Multiply the variance comparison by the physical field and level.
The row sum absorbs the joint contribution of the exponential error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Finset MeasureTheory LeeYang PhaseDiagram Moderate
open Chance (selected both force vacant)
open scoped Classical

variable {T : Type} [Fintype T] [DecidableEq T]
  {N : ℕ+} {a b : Fin N}

variable {c d : Fin N} {H : Space N T → ℝ} {β h s t L p M C : ℝ}

open LayerBridge.Capacity (mean_const_mul)
open Variance (chance)

variable {hab : a ≠ b}

theorem total {W : ℝ} (g : Model hab H h) (e : Input hab H c d h t C)
    (B : Invoice hab H c d h t L p W) (hp : 0 < p) (hp₁ : p ≤ 1/2)
    (hh : 0 < h) (he : h = p*t) (hL : 8 ≤ L)
    (hW : 0 < W) (hC : 0 < C) (hM : 0 ≤ M) :
    h*M*covariance H (square c) (square c) ≤
      4*C*W * (chance p H (fun ω σ => Upper.expense h t M (data hab H t L ω σ)) +
        (t+1)*M*Real.exp (-L/2)*Fintype.card T) := by
  have ht := pos_of_mul_pos_right (hh.trans_eq he) hp.le
  have hf := (e.covariance_le g.cont hp hp₁ hh ht hC).trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left B.diag_sum (by positivity))
      (mul_le_mul_of_nonneg_left (B.pair_sum g hp hp₁ ht hL hW) (by positivity))) hC.le)
  rw [g.sum_price ht hL]
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  have hv := mul_le_mul_of_nonneg_left hf (mul_nonneg hh.le hM)
  have hk := mul_le_mul_of_nonneg_left g.base_sum
    (show 0 ≤ p^2*4*C*W*M*Real.exp (-L/2) by positivity)
  rw [he] at hv hk ⊢
  linarith only [hv, hk]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end
