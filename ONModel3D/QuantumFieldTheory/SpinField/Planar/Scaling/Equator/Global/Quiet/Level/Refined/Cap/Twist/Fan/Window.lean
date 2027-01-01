module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Depth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Round windows nest with a strict reserve. Even at the first cut,
each actual annular change is far from the part lost in clipping. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan

open Real Set Metric

variable {k n j N : ℕ} {u p q a w c R : ℝ} {z : ℂ}

theorem at_level (h : Strip p q u) (hk : 0 < k) (hc : c ≤ 1/16)
    (hh : Height k N c u) (hn : n ≤ N) (hj : j < count k n) :
    Step p q u (angle k n j) (width k n) := by
  have hp := positive hk n
  have hi := (hh.controls hn).2
  have h₂ := relative_mem N n
  refine ⟨h,?_,?_,?_⟩
  · have hv := mul_le_mul_of_nonneg_right hc hp.le
    linarith only [hi,mul_le_mul_of_nonneg_right hv h₂.1.le,
      mul_le_mul_of_nonneg_left h₂.2 hp.le]
  · rcases j with _|j
    · exact .inl (first ..)
    exact .inr (le_mul_of_one_le_left hp.le (by exact_mod_cast Nat.succ_pos j))
  rw [← next]
  rcases (Nat.succ_le_of_lt hj).eq_or_lt with he|he
  · exact .inl ((congrArg (angle k n) he).trans (last hk n))
  exact .inr ((next k n (j+1)).symm.trans_le (ends hk he).2)

def window (k : ℕ) (R : ℝ) (n j : ℕ) := ball (point (angle k n j)) (R * width k n)

theorem turn (k n j : ℕ) : angle k (n+1) j = angle k n (j/2) ∨
    angle k (n+1) j = angle k n (j/2) + width k (n+1) := by
  rcases show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega with h|h
  · exact .inl ((congrArg (angle k (n+1)) h).trans (double ..))
  exact .inr ((congrArg (angle k (n+1)) h).trans (by rw [next,double]))

theorem turn_near (hk : 0 < k) (n j : ℕ) :
    dist (point (angle k (n+1) j)) (point (angle k n (j/2))) ≤ 2 * width k (n+1) := by
  have hp := positive hk (n+1)
  refine (near _ _).trans ?_
  rcases turn k n j with h|h
  · rw [h,sub_self,abs_zero]
    linarith only [hp]
  rw [h,add_sub_cancel_left,abs_of_pos hp]

theorem nested_window (hk : 0 < k) (hr : 2 ≤ R) (n j : ℕ) :
    window k R n j ⊆ parent (window k R) n j := by
  cases n with
  | zero => exact subset_univ _
  | succ n =>
    intro z hz
    refine mem_ball.mpr ((dist_triangle _ (point (angle k (n+1) j)) _).trans_lt ?_)
    have he := add_lt_add_of_lt_of_le (mem_ball.mp hz) (turn_near hk n j)
    rw [half] at he
    linarith only [he,mul_le_mul_of_nonneg_right hr (positive hk n).le]

theorem shell (hk : 0 < k) (hr : R ≤ 129) (n j : ℕ) (h : z ∈ parent (window k R) (n+1) j) :
    dist z (point (angle k (n+1) j)) ≤ 260 * width k (n+1) := by
  refine (dist_triangle _ (point (angle k n (j/2))) _).trans ?_
  have ht := turn_near hk n j
  rw [dist_comm,half] at ht
  rw [half]
  linarith only [ht,mem_ball.mp h,mul_le_mul_of_nonneg_right hr (positive hk n).le]

theorem fits (h : Step p q u a w) (hr : 128 ≤ R) (hz : z ∈ region p q (a+w) \ region p q a) :
    closedBall z (120*w) ⊆ ball (point a) (R*w) := by
  intro y hy
  exact mem_ball.mpr ((dist_triangle y z _).trans_lt
    (by linarith only [h.segment hz,mem_closedBall.mp hy,mul_le_mul_of_nonneg_right hr h.pos.le,h.pos]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan
end
