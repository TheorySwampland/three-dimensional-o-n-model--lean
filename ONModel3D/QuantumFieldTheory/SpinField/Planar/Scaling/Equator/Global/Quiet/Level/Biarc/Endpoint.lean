module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! On the unit sphere the cap with signed curvature a consists of
points y satisfying ⟪pole a,y⟫ < a. Adding a multiple of an endpoint
to the pole and the same amount to the curvature keeps that endpoint
and its tangent fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame

open Real Set
open scoped RealInnerProductSpace

variable (f : Frame) {a w s t : ℝ} {p : ℝ × ℝ}

def pole (a : ℝ) := f.normal + a • f.base

def score (a : ℝ) (y : Space) := a - ⟪f.pole a,y⟫

theorem score_eq (a : ℝ) (y : Space) :
    f.score a y = a * (1-⟪f.base,y⟫) - ⟪f.normal,y⟫ := by
  rw [score,pole,inner_add_left,real_inner_smul_left]
  ring

theorem pole_dot (a b : ℝ) : ⟪f.pole a,f.pole b⟫ = 1+a*b := by
  simp only [pole,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    f.nn,f.bb,f.bn,f.nb]
  ring

def anchor (a w s : ℝ) := f.point (1-w^2/2) (s*w*side a w) (a*w^2/2)

theorem anchor_unit (ha : |a| ≤ 10) (hw : w ∈ small) (hs : s^2 = 1) :
    ⟪f.anchor a w s,f.anchor a w s⟫ = 1 := by
  rw [anchor,point_inner,← sq (s*w*_),mul_pow,mul_pow,hs,side_sq ha hw]
  ring

theorem anchor_base (a w s : ℝ) : ⟪f.base,f.anchor a w s⟫ = 1-w^2/2 := by
  simp only [anchor,point,inner_add_right,real_inner_smul_right,f.bb,f.bt,f.bn]
  ring

theorem anchor_normal (a w s : ℝ) : ⟪f.normal,f.anchor a w s⟫ = a*w^2/2 := by
  simp only [anchor,point,inner_add_right,real_inner_smul_right,f.nb,f.nt,f.nn]
  ring

theorem anchor_tangent (a w s : ℝ) : ⟪f.tangent,f.anchor a w s⟫ = s*w*side a w := by
  simp only [anchor,point,inner_add_right,real_inner_smul_right,f.tb,f.tt,f.tn]
  ring

theorem anchor_pole (a b w s : ℝ) :
    ⟪f.pole a,f.anchor b w s⟫ = a+(b-a)*w^2/2 := by
  rw [pole,inner_add_left,real_inner_smul_left,anchor_base,anchor_normal]
  ring

theorem anchor_distance (ha : |a| ≤ 10) (hw : w ∈ small) (hs : s^2 = 1) :
    ‖f.anchor a w s - f.base‖ = w := by
  rw [norm_sub_rev,← sq_eq_sq₀ (norm_nonneg _) hw.1,norm_sub_sq_real,f.norm_base,
    ← real_inner_self_eq_norm_sq,anchor_unit f ha hw hs,anchor_base]
  ring

theorem anchor_pair (p : ℝ × ℝ) (w : ℝ) :
    ⟪f.anchor p.1 w (-1),f.anchor p.2 w 1⟫ = 1 - w^2/2 * spread p w := by
  rw [anchor,anchor,point_inner,spread]
  ring

def rail (a w s t : ℝ) := f.pole a + t • f.anchor a w s

theorem rail_self (ha : |a| ≤ 10) (hw : w ∈ small) (hs : s^2 = 1) (t : ℝ) :
    ⟪f.rail a w s t,f.rail a w s t⟫ = 1+(a+t)^2 := by
  simp only [rail,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (f.pole a) (f.anchor a w s),pole_dot,anchor_pole,anchor_unit f ha hw hs]
  ring

theorem rail_pair (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small) :
    ⟪f.rail p.1 w (-1) t,f.rail p.2 w 1 (clock p w t)⟫ =
      1+(p.1+t)*(p.2+clock p w t) := by
  simp only [rail,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (f.pole p.2) (f.anchor p.1 w (-1)),pole_dot,anchor_pole,anchor_pair]
  linear_combination w^2/2 * clock_eq hp hw ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame
end
