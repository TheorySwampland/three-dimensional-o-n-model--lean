module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read the same finite visit in either direction. At the first crossing
of the exponential threshold the last speed pays for the whole prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Finset Real

/-- Advance from the initial point toward the endpoint of a visit. -/
def atStep (n m j : ℕ) : ℕ := if n ≤ m then n+j else n-j

def amount (w : ℕ → ℝ) (n m j : ℕ) : ℝ :=
  ∑ i ∈ range (j+1), w (atStep n m i)

variable {n m i j k : ℕ} {w : ℕ → ℝ} {ε ρ : ℝ}

theorem start (n m : ℕ) : atStep n m 0 = n := by simp [atStep]

theorem finish (n m : ℕ) : atStep n m (Nat.dist n m) = m := by
  unfold atStep Nat.dist
  split <;> omega

theorem distance (hj : j ≤ Nat.dist n m) : Nat.dist n (atStep n m j) = j := by
  unfold atStep
  unfold Nat.dist at *
  split <;> omega

theorem nearby (hi : i ≤ j) (hj : j ≤ Nat.dist n m) :
    Nat.dist (atStep n m j) (atStep n m i) = j-i := by
  unfold atStep
  unfold Nat.dist at *
  split <;> omega

theorem lower (hj : j ≤ Nat.dist n m) : min n m ≤ atStep n m j := by
  unfold atStep
  unfold Nat.dist at *
  split <;> omega

theorem last_le (hw : ∀ i, 0 ≤ w i) (n m j : ℕ) :
    w (atStep n m j) ≤ amount w n m j := by
  rw [amount,sum_range_succ]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => hw _)

theorem amount_nonneg (hw : ∀ i, 0 ≤ w i) (n m j : ℕ) :
    0 ≤ amount w n m j := (hw _).trans (last_le hw n m j)

/-- Exponentially small at the beginning of a long visit and equal
to the specified total at the far endpoint. -/
def threshold (ε ρ : ℝ) (d j : ℕ) : ℝ := ε * exp (-ρ * ((d : ℝ) - j))

structure Crossing (w : ℕ → ℝ) (ε ρ : ℝ) (n m j : ℕ) : Prop where
  index : j ≤ Nat.dist n m
  high : threshold ε ρ (Nat.dist n m) j ≤ amount w n m j
  early : ∀ i < j, amount w n m i < threshold ε ρ (Nat.dist n m) i

theorem crossing (h : ε ≤ amount w n m (Nat.dist n m)) (ρ : ℝ) :
    ∃ j, Crossing w ε ρ n m j := by
  classical
  have hd : threshold ε ρ (Nat.dist n m) (Nat.dist n m) ≤
      amount w n m (Nat.dist n m) := by simpa [threshold] using h
  have he : ∃ j, threshold ε ρ (Nat.dist n m) j ≤ amount w n m j := ⟨_,hd⟩
  exact ⟨Nat.find he, Nat.find_min' he hd, Nat.find_spec he,
    fun _ hi => lt_of_not_ge (Nat.find_min he hi)⟩

namespace Crossing

variable (h : Crossing w ε ρ n m j)
include h

theorem before (hi : i < j) :
    amount w n m i < exp (-ρ * ((j:ℝ)-i)) * amount w n m j := by
  refine (h.early _ hi).trans_le (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left h.high (exp_pos _).le))
  rw [threshold,threshold,mul_left_comm,← exp_add]
  congr 2
  ring

theorem share (hε : 0 < ε) :
    (1 - exp (-ρ)) * amount w n m j ≤ w (atStep n m j) := by
  have hp : 0 < amount w n m j := (mul_pos hε (exp_pos _)).trans_le h.high
  cases j with
  | zero =>
    rw [sub_mul,one_mul]
    exact (sub_le_self _ (mul_pos (exp_pos _) hp).le).trans_eq (by simp [amount])
  | succ i =>
    have ht := h.before (Nat.lt_succ_self i)
    rw [Nat.cast_succ,add_sub_cancel_left,mul_one] at ht
    have he : amount w n m (i+1) = amount w n m i + w (atStep n m (i+1)) :=
      sum_range_succ _ _
    linarith only [ht,he]

theorem backward (hw : ∀ i, 0 ≤ w i) (hε : 0 < ε)
    {K : ℝ} (hK : 0 < K) (hk : 0 < k) (hj : k ≤ j)
    (he : K * exp (-ρ * k) < 1 - exp (-ρ)) :
    K * w (atStep n m (j-k)) < w (atStep n m j) := by
  have ht := h.before (show j-k < j by omega)
  rw [Nat.cast_sub hj,sub_sub_cancel] at ht
  have hp := (mul_pos hε (exp_pos _)).trans_le h.high
  refine (mul_lt_mul_of_pos_left ((last_le hw _ _ _).trans_lt ht) hK).trans_le ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right he.le hp.le).trans (h.share hε)

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
