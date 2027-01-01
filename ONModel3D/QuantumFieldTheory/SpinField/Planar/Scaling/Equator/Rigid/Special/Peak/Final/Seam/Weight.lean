module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Sensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Transport the true magnetic source, including its removed part, between absolute grids. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

def Matches (F : Frame) (s : ℝ) (f g : Point 2 → ℝ) :=
  ∀ y, g (exp (-s) • y) = sourceUnit F s * f y

theorem gain_scale (F : Frame) (s t : ℝ) :
    gain F.ν (F.t+s) (exp (t-s)) = sourceUnit F s * gain F.ν F.t (exp t) := by
  rw [gain,gain,log_exp,log_exp,exp_sub,show F.t+s+(t-s) = F.t+t by ring,sourceUnit,magnet]
  have h := amp_pos F.ν F.t
  have h' := amp_pos F.ν (F.t+s)
  have h'' := amp_pos F.ν (F.t+t)
  field_simp

theorem length_scale (s t a : ℝ) (y : Point 2) :
    Single.length t a 0 (exp (-s) • y) = Single.length (t+s) a 0 y - s := by
  rw [Single.length,Single.length,add_zero,add_zero,smul_smul,← exp_add,← neg_add]
  ring

theorem matching (F : Frame) (w : Window) (s t a : ℝ) :
    Matches F s (Single.field F w (t+s) a 0)
      (Single.field (rebase F s) (resize w s) t a 0) := by
  intro y
  simp only [Single.field,Frame.source,Single.window,resize,add_zero,length_scale,cut_scale]
  change cut w.f y * gain F.ν (F.t+s) _ = _
  rw [gain_scale,mul_left_comm]

namespace Matches

variable (h : Matches F s f g)
include h

theorem removed (u : ℝ) :
    Matches F s (F.removed u 0 f) ((rebase F s).removed (exp (-s)*u) 0 g) := by
  intro y
  rw [Frame.removed,Frame.removed,Frame.position_zero,Frame.position_zero,
    sub_zero,sub_zero,h,cut_scale,mul_assoc]

theorem field : (rebase F s).field g = F.field f := by
  funext ξ
  have he := scale_integral s (fun y => g y * (rebase F s).point y ξ)
  apply mul_left_cancel₀ (pow_ne_zero 3 (exp_pos s).ne')
  change (exp s)^3 * (∫ y, g y * (rebase F s).point y ξ) = (exp s)^3 * ∫ y, f y * F.point y ξ
  rw [← he,← integral_const_mul (exp s ^ 3)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [h,point,Pi.smul_apply,smul_eq_mul,sourceUnit]
  have hp := magnet_pos F s
  field_simp

theorem weight : (rebase F s).weight g = F.weight f := by
  unfold Frame.weight
  rw [h.field]

theorem mean (X : Observable) : (rebase F s).mean g X = F.mean f X := by
  rw [Frame.mean,h.weight]
  rfl

end Matches

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
