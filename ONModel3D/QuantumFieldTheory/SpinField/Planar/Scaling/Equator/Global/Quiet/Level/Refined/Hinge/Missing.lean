module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Bisect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The central cap can exceed the two end caps only near the common contacts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge

open Set Metric Real Filter
open Bow (Readout)
open Bow.Fan
open Latitude (belt widths)
open Congruence (Aim)
open scoped Topology

variable {θ d r s C : ℝ}

open Biarc
open Tip (altitude east)
open scoped RealInnerProductSpace Pointwise

variable {a b m t w l e : ℝ} {x y : Space}

theorem coordinate (y x : Space) (i : Fin 3) : |y i-x i| ≤ ‖y-x‖ := component (y-x) i

theorem shift_height (ha : |a| ≤ w) (hx : ‖x‖ = 1) :
    |altitude a 0 x - x 0| ≤ w^2/2 + w*|x 1| := by
  have he : altitude a 0 x - x 0 = (cos a-1)*x 0 + sin a*x 1 := by
    simp only [altitude,east,cos_zero,sin_zero]
    ring
  rw [he]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
    exact (mul_le_of_le_one_right (by linarith only [cos_le_one a])
      ((component _ _).trans_eq hx)).trans (by linarith only [cosine ha])
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_sin_le_abs.trans ha) (abs_nonneg _)

theorem near_height (hx : ‖x‖ = 1) (he : ‖x-tip r e‖ ≤ 2000000000000*w)
    (ha : |a| ≤ w) :
    |altitude a 0 x - x 0| ≤ 3000000000000*w^2 := by
  have hs := (coordinate x (tip r e) 1).trans he
  rw [tip,triple_one,sub_zero] at hs
  linarith only [shift_height ha hx,mul_le_mul_of_nonneg_left hs
    ((abs_nonneg _).trans ha),sq_nonneg w]

theorem rise_height (hd : d ∈ Ioc (0:ℝ) (1/1000)) :
    d/2 ≤ sin d := by
  have hp := pow_le_pow_left₀ hd.1.le hd.2 2
  linarith only [sin_ge_sub_cube hd.1.le,mul_le_mul_of_nonneg_right hp hd.1.le,hd.1]

theorem missing (hr : r ∈ widths) (he : e^2 = 1) (hx : ‖x‖ = 1)
    (hd : d ∈ Ioc (0:ℝ) (1/1000)) (ht : ‖x-tip r e‖ ≤ 1/10)
    (h₀ : cos r < x 0) (h₁ : altitude (-d) 0 x ≤ cos r)
    (h₂ : altitude d 0 x ≤ cos r) : ‖x-tip r e‖ ≤ 10*d := by
  simp only [altitude,east,cos_zero,sin_zero,cos_neg,sin_neg] at h₁ h₂
  have hl := one_sub_sq_div_two_le_cos (x := d)
  have hm : 0 < x 0 := by linarith only [h₀,Aim.cos_width hr]
  have hu : x 0 ≤ 1 := by
    exact (le_abs_self _).trans ((component ..).trans_eq hx)
  have hp := mul_le_mul_of_nonneg_right hl hm.le
  have hq := mul_le_of_le_one_right (sq_nonneg d) hu
  have hd' := rise_height hd
  have hb : x 0 - cos r ≤ d^2/2 := by linarith only [h₁,h₂,hp,hq]
  have hi : |x 1| ≤ d := by
    apply le_of_mul_le_mul_left _ (half_pos hd.1)
    have hs := mul_le_mul_of_nonneg_right hd' (abs_nonneg (x 1))
    rcases le_total 0 (x 1) with h|h
    · rw [abs_of_nonneg h] at hs ⊢
      linarith only [h₀,h₂,hp,hq,hs]
    rw [abs_of_nonpos h] at hs ⊢
    linarith only [h₀,h₁,hp,hq,hs]
  refine near_tip hr he hx hd.1 (by linarith only [h₀,sq_nonneg d]) ?_ ?_
  · have hc := (coordinate x (tip r e) 2).trans ht
    rw [tip,triple_two] at hc
    have hm := sin_ge_sub_cube (Latitude.widths_pos hr).le
    rcases sq_eq_one_iff.mp he with h|h <;> rw [h] at hc ⊢ <;>
      linarith only [abs_le.mp hc,hm,pow_le_pow_left₀ (Latitude.widths_pos hr).le hr.2.le 3,hr.1]

  have ht' := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at ht'
  linarith only [ht',sq_nonneg d,mul_le_mul hb
    (show x 0+cos r ≤ 2 by linarith only [hu,cos_le_one r])
    (by linarith only [hm,Aim.cos_width hr]) (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge
end
