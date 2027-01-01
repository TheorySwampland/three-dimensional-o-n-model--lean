module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Mask
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Changing the macroscopic length unit leaves the discrete
magnetic coefficients exactly unchanged, including the smeared
cells inside the two marked regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Unit

open Real Set Stress.Fixed Critical MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open Selection.Speed (spacing)

variable {F : Frame} {B d r u v w b M C a q l σ K H E x : ℝ} {z : Site}
    {f g ω : Point 2 → ℝ}

theorem pulled (h : 0 < B) (F : Frame) (hf : PositiveSource f M) :
    PositiveSource (pull F B f) (B^3 / ratio F B * M) := by
  have hc := hf.compact.comp_homeomorph (Homeomorph.smulOfNeZero B h.ne')
  have hm := (integrable_comp_smul_iff volume f h.ne').mpr hf.integrable
  refine ⟨⟨hm.const_mul _,hc.smul_left (f := fun _ => B^3 / ratio F B)⟩,fun y => ?_⟩
  have hp := ratio_pos F B
  exact ⟨mul_nonneg (by positivity) (hf.range _).1,
    mul_le_mul_of_nonneg_left (hf.range _).2 (by positivity)⟩

theorem fraction (h : 0 < B) (F : Frame) (x : Point 2) (z : Site) :
    (frame F B).fraction x z = F.fraction (B • x) z := by
  have he (y : Point 2) : (frame F B).portion x z y =
      B^3 * F.portion (B • x) z (B • y) := by
    rw [Frame.portion,Frame.portion,cell h,kernel_scale h,smul_sub]
    split <;> simp
  rw [Frame.fraction,Frame.fraction]
  simp only [he,integral_const_mul]
  rw [integral_scaled h (F.portion (B • x) z),mul_inv_cancel_left₀ (by positivity)]

theorem site (h : 0 < B) (F : Frame) (f : Point 2 → ℝ) :
    (frame F B).site (pull F B f) = F.site f := by
  funext z
  let g := fun y => f y * F.fraction y z
  have he (x : Point 2) : pull F B f x * (frame F B).fraction x z =
      B^3 / ratio F B * g (B • x) := by rw [fraction h,pull,mul_assoc]
  rw [Frame.site,Frame.site]
  simp only [he,integral_const_mul]
  rw [integral_scaled h g]
  change B^3 / ratio F B * ((B^3)⁻¹ * ∫ x, g x) / amp F.ν (F.t+log B) =
    (∫ x, g x) / amp F.ν F.t
  have ha := amp_pos F.ν F.t
  have hb := amp_pos F.ν (F.t+log B)
  unfold ratio
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Unit
end
