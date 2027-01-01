module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Unit.Site
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same finite graph covers a source in both length units.
The application to the annulus price uses only this direction. -/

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

theorem covers (h : 0 < B) {D : Finset Site}
    (hc : (frame F B).CoversField (pull F B f) D) : F.CoversField f D := by
  intro y hy k hk
  have hp := ratio_pos F B
  refine hc (B⁻¹ • y) ?_ k ?_
  · rw [pull,smul_inv_smul₀ h.ne']
    exact mul_ne_zero (by positivity) hy
  rw [← mul_le_mul_iff_right₀ h]
  have he (w : Point 2) : B * ‖w‖ = ‖B • w‖ := by rw [norm_smul,Real.norm_of_nonneg h.le]
  rw [dist_eq_norm,he,smul_sub,position h,
    smul_inv_smul₀ h.ne',← dist_eq_norm]
  rw [exp_neg,time h,mul_add]
  change _ ≤ B * (F.ρ / B) + _
  rw [mul_div_cancel₀ _ h.ne',mul_inv_rev,← mul_assoc,mul_inv_cancel₀ h.ne',
    one_mul,← exp_neg]
  exact hk

theorem region (h : 0 < B) (F : Frame) (z : Site) (u : ℝ) :
    (frame F B).region z (u/B) = F.region z u := by
  rw [Frame.region,Frame.region,time h,show 8*(u/B)*(exp F.t*B) = 8*u*exp F.t by field_simp]

theorem distance (h : 0 < B) (F : Frame) (z : Site) :
    ‖(frame F B).position z‖ = ‖F.position z‖/B := by
  rw [eq_div_iff h.ne',mul_comm]
  simpa only [norm_smul,Real.norm_of_nonneg h.le] using congrArg norm (position h F z)

theorem weight (h : 0 < B) (F : Frame) (f : Point 2 → ℝ) :
    (frame F B).weight (pull F B f) = F.weight f := by
  funext σ
  rw [Frame.weight,Frame.weight,field h]

theorem mass (h : 0 < B) (F : Frame) (f : Point 2 → ℝ) :
    (frame F B).mass (pull F B f) = F.mass f := by rw [Frame.mass,weight h]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Unit
end
