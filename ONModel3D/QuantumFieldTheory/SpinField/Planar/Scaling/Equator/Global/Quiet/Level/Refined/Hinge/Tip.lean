module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Meridian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Chord distance to a polar contact in terms of axial and vertical coordinates. -/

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

def tip (r e : ℝ) := triple (cos r) 0 (e*sin r)

theorem unit_components (x : Space) :
    ‖x‖^2 = x 0^2+x 1^2+x 2^2 := by
  rw [← real_inner_self_eq_norm_sq,dot,Matrix.vec3_dotProduct]
  change x 0*x 0+x 1*x 1+x 2*x 2 = _
  ring

theorem unit_tip (he : e^2 = 1) (r : ℝ) : ‖tip r e‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,unit_components,tip,
    triple_zero,triple_one,triple_two,mul_pow,he]
  linarith only [sin_sq_add_cos_sq r]

theorem norm_tip (he : e^2 = 1) (hx : ‖x‖ = 1) (r : ℝ) :
    ‖x-tip r e‖^2 = 2-2*(cos r*x 0+sin r*(e*x 2)) := by
  rw [norm_sub_sq_real,hx,unit_tip he,dot,Matrix.vec3_dotProduct]
  change (1:ℝ)^2-2*(x 0*cos r + x 1*0 + x 2*(e*sin r))+1^2 = _
  ring

theorem tip_bound (hr : r ∈ widths) (he : e^2 = 1) (hx : ‖x‖ = 1)
    (ha : cos r-2*w^2 ≤ x 0) (hb : sin r-40*w^2 ≤ e*x 2) (hw : 0 < w) :
    ‖x-tip r e‖ ≤ 10*w := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),norm_tip he hx]
  have hc := mul_le_mul_of_nonneg_left ha (show 0 ≤ cos r by linarith only [Aim.cos_width hr])
  have hs := mul_le_mul_of_nonneg_left hb (Latitude.widths_sin hr).le
  linarith only [hc,hs,sin_sq_add_cos_sq r,sq_nonneg w,
    mul_le_of_le_one_left (sq_nonneg w) (cos_le_one r),
    mul_le_of_le_one_left (sq_nonneg w) (sin_le_one r)]

theorem near_tip (hr : r ∈ widths) (he : e^2 = 1) (hx : ‖x‖ = 1) (hw : 0 < w)
    (ha : cos r-2*w^2 ≤ x 0) (hb : 0 ≤ e*x 2)
    (hc : x 0^2+x 1^2 ≤ cos r^2+8*w^2) : ‖x-tip r e‖ ≤ 10*w := by
  have hl : 1/4 ≤ sin r := by
    have h := sin_ge_sub_cube (Latitude.widths_pos hr).le
    linarith only [h,pow_le_pow_left₀ (Latitude.widths_pos hr).le hr.2.le 3,hr.1]
  have hs : 1 = x 0^2+x 1^2+x 2^2 := by
    rw [← unit_components,hx,one_pow]
  apply tip_bound hr he hx ha _ hw
  have hn : 0 ≤ sin r-e*x 2 → sin r-e*x 2 ≤ 40*w^2 := by
    intro h
    have hv := mul_le_mul_of_nonneg_left (show 1/4 ≤ sin r+e*x 2 by linarith only [hl,hb]) h
    have hu : (e*x 2)^2 = x 2^2 := by rw [mul_pow,he,one_mul]
    linarith only [hv,hu,hs,hc,sin_sq_add_cos_sq r,sq_nonneg w]
  rcases le_total 0 (sin r-e*x 2) with h|h
  · linarith only [hn h]
  linarith only [h,sq_nonneg w]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge
end
