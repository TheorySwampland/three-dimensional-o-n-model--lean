module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Width

/-! Normal part of the conditional matrix and its diagonal
majorant, at the largest admissible dyadic radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Filter PhaseDiagram Moderate
open Finset
open scoped Topology

variable {T : Type} [Fintype T] [DecidableEq T] {K : Matrix T T ℝ}
  {p L Y M : ℝ} {n i j : ℕ} {B : ℕ → Matrix T T ℝ} {f : ℕ → ℝ}

namespace Estimates

theorem diagonal (h : Estimates K p L Y n B f) :
    ∑ i, upper h.psd (4 * price L n) i i ^ 2 ≤ L^20 * p * Y := by
  have hl := h.positive
  have hp := h.pos
  have hy := h.nonneg
  have hlast : 1 ≤ 8 * width L n n := by
    rw [width_last]
    linarith only [h.slack]
  have h1 := diagonal_square h.psd h.diag (4 * price L n) (n := n)
    (v := width L n) (fun j _ => width_nonneg hl.le n j) hlast
    (B := fun j => B (n-j)) (F := fun j => price L (n-j)) (f := fun j => f (n-j))
    (fun j _ => h.scale _ (Nat.sub_le n j))
  have hb : (8 * width L n 0)^2 * Fintype.card T ≤ 256 * L^3 * p * Y := by
    have ha : (8 * width L n 0)^2 ≤ 256 * L^2 * p := by
      have hn := width_nonneg hl.le n 0
      refine (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h.width_initial (by norm_num : (0:ℝ) ≤ 8)) 2).trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hp.le]
      ring
    have h2 := pow_le_pow_right₀ h.one (by decide : 2 ≤ 3)
    exact mul_le_mul (ha.trans (by gcongr)) h.card (Nat.cast_nonneg _) (by positivity)
  refine h1.trans ((add_le_add hb (sum_le_sum fun j hj => h.layer (mem_range.mp hj))).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  have h2 := mul_le_mul_of_nonneg_right (h.length le_rfl) (by positivity :
    (0:ℝ) ≤ 1280 * L^2 * p * Y)
  refine le_trans (b := 1536 * L^3 * p * Y) (by linarith only [h2]) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (absorb_sq h.slack (by norm_num) (by decide)) hp.le) hy

theorem normal (h : Estimates K p L Y n B f) :
    Upper.Normal K (L^20 / √p * Y) (L^20 * p * Y) := by
  let S := 4 * price L n
  let d (i : T) := upper h.psd S i i
  have hd : ∀ i, 0 ≤ d i := fun _ => (upper_psd h.psd S).diag_nonneg
  refine ⟨fun i j => lower h.psd S i j, d, hd, ?_, ?_, h.diagonal⟩
  · intro i j
    have hs : upper h.psd S i j ^ 2 ≤ d i * d j := entry_square (upper_psd h.psd S) i j
    have hh : upper h.psd S i j ≤ d i + d j := by
      apply le_of_sq_le_sq _ (add_nonneg (hd _) (hd _))
      nlinarith only [hs, sq_nonneg (d i), sq_nonneg (d j), mul_nonneg (hd i) (hd j)]
    have he : K i j = lower h.psd S i j + upper h.psd S i j :=
      congrArg (fun A : Matrix T T ℝ => A i j) (lower_add_upper h.psd S).symm
    linarith only [hh, he]
  · refine (h.regular le_rfl).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (pow_le_pow_right₀ h.one (by decide : 4 ≤ 20)) h.small (radius_pos _).le
      (by have := h.positive; positivity)) h.nonneg

end Estimates

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
