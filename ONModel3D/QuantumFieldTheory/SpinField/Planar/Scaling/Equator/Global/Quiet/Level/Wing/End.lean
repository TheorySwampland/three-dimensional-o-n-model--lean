module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At either fixed end use the outward tangent, with the same
normal as on the original circle. The advance is then the exact
change of curvature around that end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Set Real Biarc
open Pivot (Along center)
open scoped RealInnerProductSpace

variable {f k : Frame} {a w e x : ℝ}

def orient (f : Frame) (e : ℝ) (he : e^2 = 1) : Frame :=
  { f with hand := e*f.hand, hh := by rw [mul_pow,he,f.hh,one_mul] }

theorem tangent_orient (f : Frame) (he : e^2 = 1) :
    (orient f e he).tangent = e • f.tangent := by
  change (e*f.hand) • skew f.normal f.base = _
  exact mul_smul e f.hand (skew f.normal f.base)

structure End (f k : Frame) (a w e : ℝ) : Prop where
  radius : w ∈ Ioc (0:ℝ) (1/10^80)
  sign : e^2 = 1
  bend : |a| ≤ 10
  spot : k.base = f.anchor a w e
  pole : k.pole a = f.pole a
  tangent : ‖k.tangent-e • f.tangent‖ ≤ 12*w
  linear : ‖k.base-center f (e*w)‖ ≤ 7*w^2

theorem choose_end (f : Frame) (ha : |a| ≤ 10) (he : e^2 = 1)
    (hw : w ∈ Ioc (0:ℝ) (1/10^80)) : ∃ k, End f k a w e := by
  have hi : |e| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,he,one_pow]
  have hx : |e*w| = w := by rw [abs_mul,hi,one_mul,abs_of_pos hw.1]
  have hh : (e*w)^2 = w^2 := by rw [mul_pow,he,one_mul]
  have h : Along a (e*w) :=
    ⟨ha.trans (by norm_num),by rw [hx]; linarith only [hw.2]⟩
  let g := h.frame f
  refine ⟨orient g e he,hw,he,ha,?_,?_,?_,?_⟩
  · change f.anchor a (e*w) 1 = _
    rw [Frame.anchor,Frame.anchor,one_mul,hh,side,side,hh]
  · exact congrArg Pivot.Support.pole (h.same f)
  · rw [tangent_orient,← smul_sub,norm_smul,Real.norm_eq_abs,hi,one_mul]
    exact (h.tangent f).trans_eq (by rw [hx])
  exact (h.linear f).trans_eq (by rw [hh])

def coord (k : Frame) (y : Space) := ⟪k.tangent,y⟫

namespace End

variable (h : End f k a w e)
include h

theorem small : w ∈ Biarc.small := ⟨h.radius.1.le,by linarith only [h.radius.2]⟩

theorem unit : |e| = 1 := by
  rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,h.sign,one_pow]

theorem distance : ‖k.base-f.base‖ = w := by rw [h.spot,f.anchor_distance h.bend h.small h.sign]

theorem normal : ‖k.normal-f.normal‖ ≤ 10*w := by
  have he : k.normal-f.normal = a • (f.base-k.base) := by
    have hi := h.pole
    unfold Frame.pole at hi
    rw [smul_sub]
    rw [sub_eq_sub_iff_add_eq_add,hi]
    abel
  rw [he,norm_smul,Real.norm_eq_abs,norm_sub_rev,h.distance]
  exact mul_le_mul_of_nonneg_right h.bend h.radius.1.le

theorem score (y : Space) : k.score a y = f.score a y := by
  rw [Frame.score,Frame.score,h.pole]

theorem gain (y : Space) (t : ℝ) : f.gain a w e t y = k.score (a+t) y := by
  have hi : f.rail a w e t = k.pole (a+t) := by
    rw [Frame.rail,← h.spot,← h.pole,Frame.pole,Frame.pole,add_smul,add_assoc]
  rw [Frame.gain,Frame.score,hi]

theorem chord_error : ‖k.base-f.base-w • k.tangent‖ ≤ 19*w^2 := by
  have he : k.base-f.base-w • k.tangent =
      (k.base-center f (e*w))-w • (k.tangent-e • f.tangent) := by
    unfold Pivot.center
    module
  rw [he]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,Real.norm_of_nonneg h.radius.1.le]
  linarith only [h.linear,mul_le_mul_of_nonneg_left h.tangent h.radius.1.le]

theorem project {y : Space} (hy : ‖y-f.base‖ ≤ w) :
    |coord k y-(e*coord f y-w)| ≤ 31*w^2 := by
  have hi := abs_real_inner_le_norm (k.tangent-e • f.tangent) (y-f.base)
  rw [inner_sub_left,inner_sub_right,real_inner_smul_left,inner_sub_right,f.tb,sub_zero] at hi
  have hh := abs_real_inner_le_norm k.tangent (k.base-f.base-w • k.tangent)
  rw [inner_sub_right,inner_sub_right,k.tb,real_inner_smul_right,k.tt,k.norm_tangent,one_mul] at hh
  have hu := hi.trans (mul_le_mul h.tangent hy (norm_nonneg _)
    (mul_nonneg (by norm_num) h.radius.1.le))
  have hv := hh.trans h.chord_error
  unfold coord
  exact abs_le.mpr (by constructor <;>
    linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp hv).1,(abs_le.mp hv).2])

theorem interpolate (hx : x ∈ Icc (-w) 0) :
    ‖center k x-f.base‖ ≤ w+x+19*(-x)*w := by
  have hp := h.radius.1
  have he : w • (center k x-f.base) =
      (w+x) • (k.base-f.base) - x • (k.base-f.base-w • k.tangent) := by
    unfold Pivot.center
    module
  apply le_of_mul_le_mul_left _ hp
  rw [← Real.norm_of_nonneg hp.le,← norm_smul,he]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by linarith only [hx.1] : 0 ≤ w+x),
    Real.norm_eq_abs,abs_of_nonpos hx.2,h.distance,Real.norm_of_nonneg hp.le]
  linarith only [mul_le_mul_of_nonneg_left h.chord_error (neg_nonneg.mpr hx.2)]

end End

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
