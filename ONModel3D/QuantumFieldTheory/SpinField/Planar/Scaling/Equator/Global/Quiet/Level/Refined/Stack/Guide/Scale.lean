module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Guide.Turn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control the scaled radius and marker directly from the two arctangents.
The center correction has a favorable sign since the center lies in the disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Guide

open Set Metric Real Biarc
open Bow.Fan (Chart Wide Sweep radialSize)
open Latitude (widths belt)
open Portal (place)
open scoped Pointwise RealInnerProductSpace

variable {a b C h s r j θ : ℝ} {X Y : ℝ → Set ℂ} {g : Chart}
    {F : ℂ} {Q : Portal.Rigid}

private theorem angle (o R c : ℝ) :
    let r := arctan (o*(R+c)/2)+arctan (o*(R-c)/2)
    (1+o^2*(c^2-R^2)/4)*sin r = o*R*cos r := by
  dsimp only
  simp only [sin_add,cos_add,sin_arctan,cos_arctan]
  ring

theorem scale (ht : θ ∈ belt) (hr : r ∈ widths) (hw : Wide θ g)
    (he : |radialSize θ g r-r| ≤ 1/1000) :
    orbit (θ,r)*g.radius r ≤ 63/100 ∧ orbit (θ,r) ≤ 8 := by
  have hb : Pencil.Band (radialSize θ g r) := by
    constructor <;> linarith only [abs_le.mp he,hr.1,hr.2]
  have hp := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  have hc := hw.small r hr
  have hl := (hw.size r hr).1
  have hu : ‖g.center r‖^2-(g.radius r)^2 ≤ 0 :=
    sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) (by linarith only [hc,hl]) 2)
  have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (orbit (θ,r))) hu
  have hs := mul_nonpos_of_nonpos_of_nonneg hh
    (show 0 ≤ sin (radialSize θ g r) by linarith only [hb.sin_range.1])
  have h₁ := mul_le_mul_of_nonneg_left hb.cos_range.1
    (mul_nonneg hp.le (show 0 ≤ g.radius r by linarith only [hl]))
  have h₂ : (1+orbit (θ,r)^2*(‖g.center r‖^2-(g.radius r)^2)/4)*sin (radialSize θ g r) =
      orbit (θ,r)*g.radius r*cos (radialSize θ g r) :=
    angle (orbit (θ,r)) (g.radius r) ‖g.center r‖
  have h₃ : orbit (θ,r)*g.radius r ≤ 63/100 :=
    by linarith only [h₂,h₁,hs,hb.sin_range.2]
  exact ⟨h₃,by linarith only [h₃,mul_le_mul_of_nonneg_left hl hp.le]⟩

theorem near (hr : r ∈ widths) (hw : Wide θ g) (hd : Sweep C h X Y g)
    (hf : F ∈ sphere (axis g r b) (size g r b)) (hb : |b| ≤ 1/10^10) :
    dist F (g.center r) ≤ g.radius r + 1/1000 := by
  have hp : 0 < g.radius r := lt_of_lt_of_le (by norm_num) (hw.size r hr).1
  have hn := normal_unit hp (hd.rim r hr).start
  have hs : size g r b ≤ g.radius r + |b| := by
    rw [size,Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith only [sq_abs b,mul_nonneg hp.le (abs_nonneg b)]⟩
  have hi : dist (axis g r b) (g.center r) = |b| := by
    rw [axis,dist_eq_norm,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs]
  exact (dist_triangle F (axis g r b) (g.center r)).trans
    (by linarith only [mem_sphere.mp hf,hi,hs,hb])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Guide
end
