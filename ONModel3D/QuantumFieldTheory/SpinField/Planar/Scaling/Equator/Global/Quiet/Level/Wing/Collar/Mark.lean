module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Form
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A shifted support meets the circular cut in two possible
points. Keep the one on the specified side, and turn its normal
outwards from the condition for the endpoint estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Real Set Metric Biarc
open Pivot (Along opposite)
open Strong.Opening (inset)
open scoped RealInnerProductSpace

def sign (i : Bool) : ℝ := if i then 1 else -1
def bend (p : ℝ × ℝ) (i : Bool) := if i then p.2 else p.1
def active (p : ℝ × ℝ) (w s : ℝ) (i : Bool) := bend p i-shift w s
def mark (f : Frame) (p : ℝ × ℝ) (w l s : ℝ) (i : Bool) :=
  f.anchor (active p w s i) (center w l) (sign i)

structure Label (f : Frame) (p : ℝ × ℝ) (w l b s : ℝ) : Prop where
  room : Room w l b
  base : f.base = north
  normal : f.normal = triple 0 1 0
  bounds : |p.1| ≤ 10 ∧ |p.2| ≤ 10
  level : s ∈ Ioc 0 b

variable {f : Frame} {p : ℝ × ℝ} {w l b s : ℝ} {i : Bool} {z : ℂ}

theorem sign_abs (i : Bool) : |sign i| = 1 := by cases i <;> norm_num [sign]

namespace Label

variable (h : Label f p w l b s)
include h

theorem bend_bound (i : Bool) : |active p w s i| ≤ 11 := by
  refine h.room.shifted ?_ ⟨h.level.1.le,h.level.2⟩
  cases i
  · exact h.bounds.1
  exact h.bounds.2

theorem along (i : Bool) : Along (active p w s i) (sign i*center w l) := by
  refine ⟨h.bend_bound _,?_⟩
  rw [abs_mul,sign_abs,one_mul,abs_of_pos h.room.central.1]
  unfold center
  linarith only [h.room.scale.2,h.room.length.1]

def forward (h : Label f p w l b s) (i : Bool) := (h.along i).frame f
def reversed (h : Label f p w l b s) (i : Bool) := opposite (h.forward i)

theorem base_at (i : Bool) : (h.forward i).base = mark f p w l s i := by
  have hh : (sign i*center w l)^2 = (center w l)^2 := by
    rw [mul_pow,← sq_abs (sign i),sign_abs,one_pow,one_mul]
  change f.anchor _ _ 1 = _
  rw [mark,Frame.anchor,Frame.anchor,one_mul,hh,side,side,hh]

theorem unit (i : Bool) : ‖mark f p w l s i‖ = 1 :=
  (h.base_at i) ▸ (h.forward i).norm_base

theorem radius (i : Bool) : ‖mark f p w l s i-f.base‖ = center w l := by
  rw [← h.base_at]
  exact ((h.along i).dist f).trans (by rw [abs_mul,sign_abs,one_mul,abs_of_pos h.room.central.1])

theorem price_score (i : Bool) (y : Space) :
    (h.reversed i).score (-active p w s i) y = -f.score (active p w s i) y := by
  let a := active p w s i
  have hh : (h.forward i).pole a = f.pole a := congrArg Pivot.Support.pole ((h.along i).same f)
  have he : (h.reversed i).pole (-a) = -f.pole a := by
    rw [← hh]
    change -(h.forward i).normal + (-a) • (h.forward i).base =
      -((h.forward i).normal + a • (h.forward i).base)
    rw [neg_smul,neg_add]
  change (h.reversed i).score (-a) y = -f.score a y
  rw [Frame.score,Frame.score,he,inner_neg_left]
  ring

omit h in
theorem score_at (i : Bool) : f.score (active p w s i) (mark f p w l s i) = 0 := by
  rw [Frame.score,mark,f.anchor_pole]
  ring

theorem tangent (i : Bool) :
    w/2 ≤ sign i*coord f (mark f p w l s i) := by
  have hs := (h.along i).side_small
  have he : (sign i*center w l)^2 = (center w l)^2 := by
    rw [mul_pow,← sq_abs (sign i),sign_abs,one_pow,one_mul]
  have ht : side (active p w s i) (sign i*center w l) = side (active p w s i) (center w l) := by
    rw [side,side,he]
  rw [he,ht] at hs
  have hu : 3/4 ≤ side (active p w s i) (center w l) := by
    linarith only [(abs_le.mp hs).1,pow_le_pow_left₀ h.room.central.1.le h.room.central.2 2]
  rw [coord,mark,f.anchor_tangent,← mul_assoc,← mul_assoc,← sq,← sq_abs (sign i),sign_abs,
    one_pow,one_mul]
  have hi := mul_le_mul_of_nonneg_left hu h.room.central.1.le
  unfold center at hi ⊢
  linarith only [hi,h.room.length.2,h.room.scale.1]

theorem offset_bound (i : Bool) (z : ℂ) :
    |offset w l z| ≤ ‖stereo z-mark f p w l s i‖ := by
  have hh := abs_norm_sub_norm_le (stereo z-f.base) (mark f p w l s i-f.base)
  rw [sub_sub_sub_cancel_right,h.radius,h.base] at hh
  exact hh

theorem near_tangent (i : Bool) (z : ℂ) :
    w/2-‖stereo z-mark f p w l s i‖ ≤ sign i*coord f (stereo z) := by
  have hh := abs_real_inner_le_norm f.tangent (stereo z-mark f p w l s i)
  rw [f.norm_tangent,one_mul,inner_sub_right] at hh
  have hu := h.tangent i
  have he : |sign i*(coord f (stereo z)-coord f (mark f p w l s i))| ≤
      ‖stereo z-mark f p w l s i‖ := by rw [abs_mul,sign_abs,one_mul]; exact hh
  linarith only [(abs_le.mp he).1,hu]

def frame (h : Label f p w l b s) (i : Bool) := (h.reversed i).disk (l/1000)
def view (h : Label f p w l b s) (i : Bool) :=
  (h.reversed i).disk (10^8*b) ∩ inset (shell f p w l) s

theorem in_frame (hz : z ∈ h.frame i) :
    ‖stereo z-mark f p w l s i‖ < l/1000 := by
  rw [← h.base_at]
  exact hz

theorem interval (hz : z ∈ h.frame i) :
    |offset w l z| ≤ l/1000 ∧ s < sign i * coord f (stereo z) := by
  have hd := h.in_frame hz
  exact ⟨(h.offset_bound _ _).trans hd.le,by
    linarith only [h.near_tangent i z,hd,h.room.length.2,h.room.scale_gap,
      h.room.scale.1,h.level.2]⟩

end Label

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
