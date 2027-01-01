module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Circle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Quantitative control of the two coordinate systems at large reflection radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric
open Corner (circle flip)
open EuclideanGeometry (inversion)
open Refined.Congruence (Coordinate Ruler Pencil OpenChart)
open Refined.Cell (envelope)
open scoped Topology

variable {p w x y z : ℂ} {r t b u s : ℝ}

structure Distant (p w : ℂ) (r b : ℝ) : Prop where
  large : 10^5 ≤ r
  room : ‖w‖ ≤ 3/2
  positive : 0 < b
  small : b ≤ 2
  meet : r^2+b^2 = dist w p^2

def shift (w z : ℂ) := z-w

theorem shifted (w : ℂ) (x y : ℂ) : dist (shift w x) (shift w y) = dist x y := by
  simp only [shift,dist_eq_norm,sub_sub_sub_cancel_right]

theorem chart (hu : u ∈ Ioo (1:ℝ) 2) (hz : z ∈ envelope u) : ‖z‖ ≤ 42/10 := by
  have hh := mem_ball_zero_iff.mp hz
  unfold Cell.chartRadius at hh
  linarith only [hu.2,hh]

namespace Distant

variable (h : Distant p w r b)
include h

theorem pos : 0 < r := lt_of_lt_of_le (by norm_num) h.large

theorem near : r ≤ dist w p ∧ dist w p ≤ r+2 := by
  have hi : b^2 ≤ (2:ℝ)^2 := pow_le_pow_left₀ h.positive.le h.small _
  exact ⟨(sq_le_sq₀ h.pos.le dist_nonneg).mp (by linarith only [h.meet,sq_nonneg b]),
    (sq_le_sq₀ dist_nonneg (add_nonneg h.pos.le zero_le_two)).mp
      (by linarith only [h.meet,h.pos,hi])⟩

theorem pole : 1000 < ‖p‖ := by
  have he := dist_triangle w 0 p
  rw [dist_zero_left,dist_zero_right] at he
  linarith only [he,h.room,h.near.1,h.large]

theorem distances (hx : dist x w ≤ 6) :
    999/1000*r ≤ dist x p ∧ dist x p ≤ 1001/1000*r :=
  ⟨by linarith only [hx,h.near.1,h.large,dist_triangle w x p,dist_comm x w],
    by linarith only [hx,h.near.2,h.large,dist_triangle x w p]⟩

theorem remote (hx : dist x w ≤ 6) : 12 < dist x p :=
  by linarith only [(h.distances hx).1,h.large]

theorem ratio (hx : dist x w ≤ 6) (hy : dist y w ≤ 6) :
    100/101 ≤ r^2 / (dist x p*dist y p) ∧ r^2 / (dist x p*dist y p) ≤ 101/100 := by
  have hp : 0 < dist x p * dist y p :=
    mul_pos (lt_trans (by norm_num) (h.remote hx)) (lt_trans (by norm_num) (h.remote hy))
  have hr := h.pos
  have hu := mul_le_mul (h.distances hx).2 (h.distances hy).2 dist_nonneg (by positivity)
  have hl := mul_le_mul (h.distances hx).1 (h.distances hy).1 (by positivity) dist_nonneg
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [hu,hl,sq_nonneg r]

theorem distortion (hx : dist x w ≤ 6) (hy : dist y w ≤ 6) :
    dist (circle p r x) (circle p r y) ≤ 101/100 * dist x y ∧
      dist x y ≤ 101/100 * dist (circle p r x) (circle p r y) := by
  have h₁ := dist_pos.mp (lt_trans (by norm_num) (h.remote hx))
  have h₂ := dist_pos.mp (lt_trans (by norm_num) (h.remote hy))
  rw [inverse,EuclideanGeometry.dist_inversion_inversion h₁ h₂]
  refine ⟨mul_le_mul_of_nonneg_right (h.ratio hx hy).2 dist_nonneg,?_⟩
  rw [← mul_assoc]
  exact le_mul_of_one_le_left dist_nonneg (by linarith only [(h.ratio hx hy).1])

theorem displacement : dist (circle p r w) w ≤ 1/100 := by
  have hp := h.pos.trans_le h.near.1
  have hk : 0 < dist w p^2 := by positivity
  have hl := (sq_le_sq₀ h.positive.le zero_le_two).mpr h.small
  have he : r^2*(dist w p ^ 2)⁻¹ - 1 = -(b^2)/dist w p^2 := by
    rw [← div_eq_mul_inv,div_sub_one hk.ne']
    congr 1
    linarith only [h.meet]
  have hh (t : ℝ) : p + t • (w-p) - w = (t-1) • (w-p) := by
    rw [sub_smul,one_smul]
    abel
  rw [dist_eq_norm,circle,Corner.flip_eq,smul_smul,← dist_eq_norm w p,hh,
    he,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg hk.le,← dist_eq_norm]
  rw [div_mul_eq_mul_div,div_le_iff₀ hk]
  rw [sq (dist w p),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.large,h.near.1,hl]) hp.le

end Distant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
