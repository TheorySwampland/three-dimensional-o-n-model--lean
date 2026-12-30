module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Frame
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two elementary turns of an oriented spherical frame.
Each preserves both the scalar product and the vector product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Real Matrix WithLp
open scoped RealInnerProductSpace

def triple (a b c : ℝ) : Space := toLp 2 ![a,b,c]

theorem triple_zero (a b c : ℝ) : triple a b c 0 = a := rfl
theorem triple_one (a b c : ℝ) : triple a b c 1 = b := rfl
theorem triple_two (a b c : ℝ) : triple a b c 2 = c := rfl

theorem space_ext {x y : Space} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) (h₂ : x 2 = y 2) :
    x = y := by
  rw [WithLp.ext_iff]
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

theorem skew_zero (x y : Space) : skew x y 0 = x 1*y 2-x 2*y 1 := rfl
theorem skew_one (x y : Space) : skew x y 1 = x 2*y 0-x 0*y 2 := rfl
theorem skew_two (x y : Space) : skew x y 2 = x 0*y 1-x 1*y 0 := rfl

structure Turn where
  act : Space → Space
  inner : ∀ x y, ⟪act x,act y⟫ = ⟪x,y⟫
  oriented : ∀ x y, skew (act x) (act y) = act (skew x y)

namespace Turn

def frame (m : Turn) (f : Frame) : Frame where
  base := m.act f.base
  normal := m.act f.normal
  hand := f.hand
  bb := (m.inner ..).trans f.bb
  nn := (m.inner ..).trans f.nn
  bn := (m.inner ..).trans f.bn
  hh := f.hh

theorem tangent (m : Turn) (f : Frame) (y : Space) :
    ⟪(m.frame f).tangent,m.act y⟫ = ⟪f.tangent,y⟫ := by
  change ⟪f.hand • skew (m.act f.normal) (m.act f.base),_⟫ = _
  rw [real_inner_smul_left,m.oriented,m.inner,Frame.tangent,real_inner_smul_left]

def longitude (c s : ℝ) (h : c^2+s^2 = 1) : Turn where
  act x := triple (x 0) (c*x 1-s*x 2) (s*x 1+c*x 2)
  inner x y := by
    rw [dot,dot,vec3_dotProduct,vec3_dotProduct]
    simp only [triple_zero,triple_one,triple_two]
    linear_combination (x 1*y 1+x 2*y 2) * h
  oriented x y := by
    apply space_ext
    · simp only [skew_zero,triple_zero,triple_one,triple_two]
      linear_combination (x 1*y 2-x 2*y 1) * h
    · simp only [skew_one,skew_two,triple_zero,triple_one,triple_two]
      ring
    · simp only [skew_one,skew_two,triple_zero,triple_one,triple_two]
      ring

def meridian (c s : ℝ) (h : c^2+s^2 = 1) : Turn where
  act x := triple (c*x 0-s*x 1) (s*x 0+c*x 1) (x 2)
  inner x y := by
    rw [dot,dot,vec3_dotProduct,vec3_dotProduct]
    simp only [triple_zero,triple_one,triple_two]
    linear_combination (x 0*y 0+x 1*y 1) * h
  oriented x y := by
    apply space_ext
    · simp only [skew_zero,skew_one,triple_zero,triple_one,triple_two]
      ring
    · simp only [skew_zero,skew_one,triple_zero,triple_one,triple_two]
      ring
    · simp only [skew_two,triple_zero,triple_one,triple_two]
      linear_combination (x 0*y 1-x 1*y 0) * h

def axial (u : Circle) : Turn :=
  longitude (u:ℂ).re (u:ℂ).im (by
    rw [sq,sq,← Complex.normSq_apply,Circle.normSq_coe])

def tilt (q : ℝ) : Turn :=
  meridian ((1-q^2)/(1+q^2)) (2*q/(1+q^2)) (by field_simp; ring)

end Turn
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end
