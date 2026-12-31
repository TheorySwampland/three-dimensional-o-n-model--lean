module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Shoulder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A frame at a point of a spherical cap. Reversing the
normal gives a frame for its opposite face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Set Real Biarc
open Tip (altitude bend)
open Terminal (sign)
open Latitude (widths)
open scoped RealInnerProductSpace

def axis (d u : ℝ) := (Tip.seamFrame (show (1:ℝ)^2 = 1 by norm_num) d u).base

theorem axis_dot (d u : ℝ) (x : Space) : ⟪axis d u,x⟫ = altitude d u x := by
  rw [axis,Tip.seam_dot]

theorem axis_unit (d u : ℝ) : ⟪axis d u,axis d u⟫ = 1 :=
  (Tip.seamFrame (show (1:ℝ)^2 = 1 by norm_num) d u).bb

def normal (e : Bool) (r d u : ℝ) (x : Space) :=
  (sign e 1 / sin r) • (cos r • x - axis d u)

theorem sign_sq (e : Bool) : sign e 1 ^ 2 = 1 := by cases e <;> norm_num [Terminal.sign]

variable {d u r : ℝ} {x : Space}

def frame (hr : r ∈ widths) (e : Bool) (x : Space) (hx : ‖x‖ = 1)
    (hp : altitude d u x = cos r) (k : ℝ) (hk : k^2 = 1) : Frame where
  base := x
  normal := normal e r d u x
  hand := k
  bb := by rw [real_inner_self_eq_norm_sq,hx,one_pow]
  nn := by
    have hs := Latitude.widths_sin hr
    have h₁ : ⟪x,axis d u⟫ = cos r := by rw [real_inner_comm,axis_dot,hp]
    have h₂ : ⟪axis d u,x⟫ = cos r := by rw [axis_dot,hp]
    rw [normal,real_inner_smul_left,real_inner_smul_right,show ∀ a b : ℝ, a*(a*b) = a^2*b by intros; ring,div_pow,sign_sq]
    simp only [real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,
      h₁,h₂,axis_unit,real_inner_self_eq_norm_sq x,hx]
    field_simp
    linarith only [sin_sq_add_cos_sq r]
  bn := by
    have hh : ⟪x,axis d u⟫ = cos r := by rw [real_inner_comm,axis_dot,hp]
    rw [normal,real_inner_smul_right,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hx,hh]
    ring
  hh := hk

theorem score (hr : r ∈ widths) (e : Bool) (hx : ‖x‖ = 1) (hp : altitude d u x = cos r)
    {k : ℝ} (hk : k^2 = 1) (y : Space) :
    (frame hr e x hx hp k hk).score (sign e (bend r)) y =
      sign e ((altitude d u y - cos r)/sin r) := by
  rw [Frame.score_eq]
  dsimp only [frame]
  rw [normal,real_inner_smul_left,inner_sub_left,real_inner_smul_left,axis_dot]
  cases e <;> simp only [Terminal.sign,bend,Bool.false_eq_true,ite_false,ite_true] <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
