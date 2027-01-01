module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Dilation preserves the magnetic field and commutes with removing either hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open QFTInfra.Foundation (Point radius)
open Selection.Speed (spacing)
open scoped Topology

namespace Unit

variable {F : Frame} {B : ℝ}


theorem cell (h : 0 < B) (F : Frame) (x : Point 2) :
    Collision.cell (spacing (frame F B).t) x = Collision.cell (spacing F.t) (B • x) := by
  funext i
  change ⌊x i / exp (-(frame F B).t)⌋ = ⌊B * x i / exp (-F.t)⌋
  rw [exp_neg,exp_neg,time h,div_inv_eq_mul,div_inv_eq_mul]
  congr 1
  ring

theorem kernel_scale (_h : 0 < B) (F : Frame) (x : Point 2) :
    kernel (frame F B).ρ x = B^3*kernel F.ρ (B • x) := by
  change kernel (F.ρ/B) x = _
  rw [kernel,kernel,smul_smul,inv_div,
    show B / F.ρ = F.ρ⁻¹*B by rw [div_eq_mul_inv,mul_comm],
    div_pow,mul_inv_rev,mul_inv_rev,inv_div,div_eq_mul_inv]
  ring

theorem integral_scaled (h : 0 < B) (f : Point 2 → ℝ) :
    (∫ x, f (B • x)) = (B^3)⁻¹ * ∫ x, f x := by
  have he := Measure.integral_comp_smul_of_nonneg volume f B (hR := h.le)
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rwa [hd,smul_eq_mul] at he

theorem point (h : 0 < B) (F : Frame) (x : Point 2) :
    (frame F B).point x = ratio F B • F.point (B • x) := by
  funext σ
  let f := fun y : Point 2 =>
    kernel F.ρ y * ((σ (Collision.cell (spacing F.t) (B • x-y))).val 0 / amp F.ν F.t)
  have hi : (frame F B).point x σ = ∫ y, (B^3 * ratio F B) * f (B • y) := by
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [f]
    rw [cell h,kernel_scale h,smul_sub]
    unfold ratio
    change _ * (_ / amp F.ν (F.t+log B)) = _
    have ha := amp_pos F.ν F.t
    have hb := amp_pos F.ν (F.t+log B)
    field_simp
  rw [hi,integral_const_mul,integral_scaled h,Pi.smul_apply,smul_eq_mul]
  change B^3 * ratio F B * ((B^3)⁻¹ * ∫ y, f y) = ratio F B * ∫ y, f y
  field_simp

theorem field (h : 0 < B) (F : Frame) (f : Point 2 → ℝ) :
    (frame F B).field (pull F B f) = F.field f := by
  funext σ
  let q := fun x : Point 2 => f x * F.point x σ
  have hi : (frame F B).field (pull F B f) σ = ∫ x, B^3 * q (B • x) := by
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [pull,q]
    rw [point h,Pi.smul_apply,smul_eq_mul]
    have he := ratio_pos F B
    field_simp
  rw [hi,integral_const_mul,integral_scaled h,mul_inv_cancel_left₀ (pow_ne_zero _ h.ne')]
  rfl

theorem removed (h : 0 < B) (F : Frame) (f : Point 2 → ℝ) (z : Site) (u : ℝ) :
    (frame F B).removed (u/B) z (pull F B f) = pull F B (F.removed u z f) := by
  funext x
  rw [Frame.removed,scaled_cut h,smul_sub,position h,pull,pull,Frame.removed,mul_assoc]

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
