module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Start with a single short strip at the old longitude. Its length
is already enough to contain the outer wing of the next comparison.
The later readings all use one smaller window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip Wing
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace
open scoped Classical

def point (q r v w : ℝ) (j : ℕ) :=
  min (last q r) (first q r + stride q v + j*stride q w)

structure Plan (θ r q v w h d L : ℝ) : Prop where
  angle : θ ∈ belt
  radius : r ∈ widths
  first_step : Step q v L d
  next_step : Step q w L d
  short : h ∈ Icc 0 1
  seed : 10*w ≤ stride q v

namespace Plan

variable {θ r q v w h d L : ℝ} (p : Plan θ r q v w h d L)
include p

theorem room : first q r + stride q v ≤ last q r := by
  have hc := pow_le_pow_left₀ p.first_step.positive.le p.first_step.small 2
  unfold first last
  linarith only [hc,p.first_step.inside,(radius_bounds p.radius).1]

theorem start : first q r ≤ point q r v w 0 ∧
    ∃ a, Pass a θ r q v (first q r) (point q r v w 0) h d L 0 := by
  have he : point q r v w 0 = first q r + stride q v := by
    simp only [point,Nat.cast_zero,zero_mul,add_zero,min_eq_right p.room]
  have hi : first q r ≤ last q r := by linarith only [p.room,p.first_step.inc]
  obtain ⟨a,ha⟩ := locate p.first_step.toScale p.angle p.radius
    (t := first q r) le_rfl hi
  exact ⟨by linarith only [he,p.first_step.inc],a,ha,p.first_step,p.short,he.le,.inl ⟨rfl,rfl⟩⟩

theorem advances (j : ℕ) : first q r + 10*w ≤ point q r v w j ∧
    point q r v w j ≤ point q r v w (j+1) ∧
    point q r v w (j+1) ≤ point q r v w j + stride q w := by
  have hi := p.next_step.inc
  have hj := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hi.le
  unfold point
  rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
  refine ⟨le_min (by linarith only [p.seed,p.room]) (by linarith only [p.seed,hj]),
    min_le_min le_rfl (le_add_of_nonneg_right hi.le),?_⟩
  rw [← min_add_add_right]
  exact min_le_min (le_add_of_nonneg_right hi.le) le_rfl

theorem next (j : ℕ) : ∃ a,
    Pass a θ r q w (point q r v w j) (point q r v w (j+1)) h d L (-d) := by
  obtain ⟨hl,-,hu⟩ := p.advances j
  have hx : first q r ≤ point q r v w j := by linarith only [hl,p.next_step.wide]
  obtain ⟨a,ha⟩ := locate p.next_step.toScale p.angle p.radius hx
    (show point q r v w j ≤ last q r from min_le_left _ _)
  exact ⟨a,ha,p.next_step,p.short,hu,.inr ⟨hl,rfl⟩⟩

theorem end_point {N : ℕ} (hn : 2 ≤ N*stride q w) :
    point q r v w N = last q r := by
  refine min_eq_left ?_
  unfold first last
  linarith only [hn,p.first_step.inc,sin_le_one r,sq_nonneg q]

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
