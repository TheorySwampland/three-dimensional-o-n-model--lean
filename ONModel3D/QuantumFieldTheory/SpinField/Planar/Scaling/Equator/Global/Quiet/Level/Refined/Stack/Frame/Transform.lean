module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The explicit orthogonal transformation from the contact marker to
the left endpoint of the chord. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Filter Biarc Metric
open Latitude (widths belt)
open Bow.Fan (Chart Wide Sweep radialSize Steady)
open scoped RealInnerProductSpace

variable {C D : ℝ}
namespace Input


def normalAt (i : Input C D) (r : ℝ) :=
  (√(i.normalSq r))⁻¹ • (i.spindle r - i.width r • i.mark r)

def normalTo (i : Input C D) (r : ℝ) :=
  (√(i.normalSq r))⁻¹ • (i.target r - i.width r • place i.a)

def convert (i : Input C D) (r : ℝ) (x : Space) :=
  ⟪i.mark r,x⟫ • place i.a +
  ⟪skew (i.normalAt r) (i.mark r),x⟫ • skew (i.normalTo r) (place i.a) +
  ⟪i.normalAt r,x⟫ • i.normalTo r

theorem from_bound : VectorBound (basis C D) normalAt :=
  (spindle_bound.sub (mark_bound.scale (margin_close.left.add error_close.left))).scale
    (norm_bound.inv normal_pos.sqrt)

theorem to_bound : VectorBound (basis C D) normalTo :=
  (target_bound.sub (place_bound.scale (margin_close.left.add error_close.left))).scale
    (norm_bound.inv normal_pos.sqrt)

theorem convert_bound {x : Input C D → ℝ → Space} (h : VectorBound (basis C D) x) :
    VectorBound (basis C D) (fun i r => i.convert r (x i r)) :=
  ((place_bound.scale (mark_bound.dot h)).add ((to_bound.cross place_bound).scale
    ((from_bound.cross mark_bound).dot h))).add (to_bound.scale (from_bound.dot h))

variable (i : Input C D) {r : ℝ}

theorem from_pair (hr : r ∈ widths) (hn : 0 < i.normalSq r) :
    Pair (i.mark r) (i.spindle r) (i.width r) √(i.normalSq r) := by
  refine ⟨?_,deviation_eq (i.normal_one hr) (i.marker.edge r hr) _ _,?_,Real.sqrt_pos.mpr hn⟩
  · rw [real_inner_self_eq_norm_sq,mark,lift,stereo_unit,one_pow]
  rw [Real.sq_sqrt hn.le,normalSq,lengthSq]
  ring

theorem to_pair (ha : i.a ≤ 1/10000) (hn : 0 < i.normalSq r) (hy : 0 < i.riseSq r) :
    Pair (place i.a) (i.target r) (i.width r) √(i.normalSq r) := by
  have ht : 0 < 1-i.a^2 := by linarith only [pow_le_pow_left₀ i.chord.1.le ha 2]
  have hh : 0 < i.chordHeight := Real.sqrt_pos.mpr ht
  have hx := i.chord.1
  refine ⟨?_,?_,?_,Real.sqrt_pos.mpr hn⟩
  · rw [dot,Matrix.vec3_dotProduct]
    change √(1-i.a^2)*√(1-i.a^2)+(-i.a)*(-i.a)+0*0 = 1
    rw [Real.mul_self_sqrt ht.le]
    ring
  · rw [dot,Matrix.vec3_dotProduct]
    change i.depth r*i.chordHeight+i.shift r*(-i.a)+i.rise r*0 = _
    rw [depth,shift,width]
    field_simp
    ring
  rw [dot,Matrix.vec3_dotProduct]
  change i.depth r*i.depth r+i.shift r*i.shift r+i.rise r*i.rise r = _
  rw [rise,Real.mul_self_sqrt hy.le,Real.sq_sqrt hn.le,riseSq,normalSq]
  ring

theorem configured (hr : r ∈ widths) (ha : i.a ≤ 1/10000)
    (hn : 0 < i.normalSq r) (hy : 0 < i.riseSq r) :
    ∃ Q : Rigid, (∀ x y, Q (skew x y) = skew (Q x) (Q y)) ∧
      Q (i.mark r) = place i.a ∧ Q (i.spindle r) = i.target r ∧
      ∀ x : Space, Q x = i.convert r x := by
  have h := i.from_pair hr hn
  have k := i.to_pair ha hn hy
  refine ⟨h.turn k,h.proper k,h.marker k,h.second k,fun x => ?_⟩
  change send h.frame k.frame x = _
  rw [send,Biarc.Frame.point,Biarc.Frame.tangent,Biarc.Frame.tangent]
  change _ + ⟪(1:ℝ) • skew (i.normalAt r) (i.mark r),x⟫ •
    ((1:ℝ) • skew (i.normalTo r) (place i.a)) + _ = _
  rw [one_smul,one_smul]
  rfl

end Input

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
