module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Layer
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform sequence of circular layers cuts a long observer.
The number of steps is linear in its diameter divided by the
available preparation margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet

open Set Metric
open Refined.Piece (charge Edge edge)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {s w t a r R : ℝ} {p c z y : ℂ} {N S T : Set ℂ}
    {K L : Finset (ℂ × ℝ)} {i j : ℂ × ℝ} {m n : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}

def step (s : ℝ) := s/1000
def count (w s : ℝ) := ⌊2*w / step s⌋₊+1
def radius (p c : ℂ) (w s : ℝ) (i : ℕ) := dist p c - w + i * step s

structure Grid (p c : ℂ) (w s : ℝ) : Prop where
  center : ‖p‖ ≤ 2
  anchor : ‖c‖ = 10
  thin : s ≤ 1/10000
  positive : 0 < s
  span : s ≤ w
  small : w ≤ 1

theorem fourth (hs : 0 < s) (ht : s ≤ 1/10000) : s^4 ≤ step s := by
  have hv : s^2 ≤ s := by
    rw [sq]
    exact mul_le_of_le_one_left hs.le (by linarith only [ht])
  have hh := mul_le_mul_of_nonneg_right ht hs.le
  rw [show s^4 = (s^2)^2 by ring,step]
  exact (pow_le_pow_left₀ (sq_nonneg s) hv 2).trans (by linarith only [hh,hs])

namespace Grid

variable (h : Grid p c w s)
include h

theorem spacing : 0 < step s := div_pos h.positive (by norm_num)

theorem upper {i : ℕ} (hi : i < count w s) : (i:ℝ) * step s ≤ 2*w := by
  have hw := h.positive.trans_le h.span
  have ht := h.spacing
  exact (le_div_iff₀ h.spacing).mp ((Nat.cast_le.mpr (Nat.le_of_lt_succ hi)).trans
    (Nat.floor_le (by positivity : 0 ≤ 2*w/step s)))

theorem length : (count w s:ℝ) ≤ 2001*(w/s) := by
  have hu := h.upper (Nat.lt_succ_self ⌊2*w / step s⌋₊)
  rw [count,Nat.cast_add,Nat.cast_one,← mul_div_assoc,le_div_iff₀ h.positive]
  unfold step at hu ⊢
  linarith only [h.span,hu]

theorem low (i : ℕ) : 7 ≤ radius p c w s i := by
  have hn := dist_triangle 0 p c
  rw [dist_zero_left,h.anchor,dist_zero_left] at hn
  unfold radius
  linarith only [hn,h.center,h.small,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) h.spacing.le]

theorem high {i : ℕ} (hi : i < count w s) : radius p c w s (i+1) ≤ 15 := by
  have hn := dist_triangle p 0 c
  rw [dist_zero_right,dist_zero_left,h.anchor] at hn
  have he : step s ≤ 1 := by unfold step; linarith only [h.thin]
  unfold radius
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  linarith only [hn,h.center,h.small,h.upper hi,he]

omit h in
theorem start {z : ℂ} (hz : dist z p ≤ w) : radius p c w s 0 ≤ dist z c := by
  simp only [radius,Nat.cast_zero,zero_mul,add_zero]
  linarith only [dist_triangle p z c,dist_comm p z,hz]

theorem finish {z : ℂ} (hz : dist z p ≤ w) : dist z c < radius p c w s (count w s) := by
  have he : 2*w < (count w s:ℝ)*step s := by
    rw [count,Nat.cast_add,Nat.cast_one,← div_lt_iff₀ h.spacing]
    exact Nat.lt_floor_add_one _
  unfold radius
  linarith only [dist_triangle z p c,hz,he]

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet
end
