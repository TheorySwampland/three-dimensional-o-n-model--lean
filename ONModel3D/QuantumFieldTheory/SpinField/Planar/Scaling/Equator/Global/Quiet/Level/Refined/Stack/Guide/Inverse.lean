module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Guide.Turn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Recover an original planar point from any unit vector away from the
missing pole, including the scale and the orthogonal change of chart. -/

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

def drop (x : Space) : ℂ := ⟨2*x 1/(1+x 0),2*x 2/(1+x 0)⟩

theorem onto {x : Space} (hx : ‖x‖ = 1) (hp : -1 < x 0) :
    stereo (drop x) = x := by
  let z := drop x
  have hs : 0 < 1+x 0 := by linarith only [hp]
  have h : ⟪x,x⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hx,one_pow]
  rw [dot,Matrix.vec3_dotProduct] at h
  change x 0*x 0+x 1*x 1+x 2*x 2 = 1 at h
  have hn : ‖z‖^2 = 4*(1-x 0)/(1+x 0) := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change 2*x 1/(1+x 0)*(2*x 1/(1+x 0))+2*x 2/(1+x 0)*(2*x 2/(1+x 0)) = _
    field_simp
    linarith only [h]
  have hd : 4+‖z‖^2 = 8/(1+x 0) := by
    rw [hn]
    field_simp
    ring
  change stereo z = x
  apply space_ext
  · rw [stereo_zero,hd,hn]
    field_simp
    ring
  · rw [stereo_one,hd,show z.re = 2*x 1/(1+x 0) from rfl]
    field_simp
    ring
  · rw [stereo_two,hd,show z.im = 2*x 2/(1+x 0) from rfl]
    field_simp
    ring

theorem recover {x : Space} {o : ℝ} (ho : 0 < o) (hx : ‖x‖ = 1)
    (hp : -1 < Q.symm x 0) : ∃ z : ℂ, Q (Portal.lift o z) = x := by
  have hz := onto (show ‖Q.symm x‖ = 1 by rw [Q.symm.norm_map,hx]) hp
  exact ⟨o⁻¹ • drop (Q.symm x),by rw [Portal.lift,smul_inv_smul₀ ho.ne',hz,Q.apply_symm_apply]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Guide
end
