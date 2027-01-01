module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Display
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A normalized spherical frame for the half-space through the marker.
An arbitrary common orthogonal map acts on both the anchor and the normal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer

open Set Real Biarc
open Bow.Fan (Chart Steady Wide radialSize)
open Latitude (widths)
open Portal (pitch Tight above)
open Pencil (Band depth)
open scoped RealInnerProductSpace

variable {a u v r s j t m θ : ℝ}

def side (l j t m : ℝ) := t*j+m*l

def size (d : ℝ) := √(1+d^2)

def curvature (l j t m : ℝ) := -(t*l-m*j)/size (side l j t m)

theorem size_positive (d : ℝ) : 0 < size d := by unfold size; positivity

theorem size_eq (d : ℝ) : size d^2 = 1+d^2 := sq_sqrt (by positivity)

variable {l : ℝ}

theorem normalized (hl : l^2+j^2 = 1) (d : ℝ) :
    ⟪triple l j 0,triple l j 0⟫ = 1 ∧
    ⟪triple (-j*d) (l*d) (-1),triple (-j*d) (l*d) (-1)⟫ = size d^2 ∧
    ⟪triple l j 0,triple (-j*d) (l*d) (-1)⟫ = 0 := by
  simp only [dot,Matrix.vec3_dotProduct,triple_zero,triple_one,triple_two,size_eq]
  refine ⟨?_,?_,?_⟩
  · linear_combination hl
  · linear_combination d^2*hl
  · ring

theorem on_sphere (hl : l^2+j^2 = 1) (t m : ℝ) (R : Portal.Rigid) :
    ∃ f : Biarc.Frame, f.base = R (triple l j 0) ∧
      ∀ x : Space, f.score (curvature l j t m) (R x) =
        (x 2-(t*(l-x 0)+m*(x 1-j)))/size (side l j t m) := by
  let d := side l j t m
  let w := triple (-j*d) (l*d) (-1)
  obtain ⟨h₁,h₂,h₃⟩ := normalized hl d
  have hd := size_positive d
  let f : Biarc.Frame := {
    base := R (triple l j 0)
    normal := R ((size d)⁻¹ • w)
    hand := 1
    bb := by rw [R.inner_map_map,h₁]
    nn := by
      rw [R.inner_map_map,real_inner_smul_left,real_inner_smul_right,
        show ⟪w,w⟫ = _ from h₂]
      field_simp
    bn := by rw [R.inner_map_map,real_inner_smul_right,show ⟪triple l j 0,w⟫ = 0 from h₃,mul_zero]
    hh := one_pow _ }
  refine ⟨f,rfl,fun x => ?_⟩
  rw [f.score_eq]
  change -(t*l-m*j)/size d*(1-⟪R (triple l j 0),R x⟫) -
    ⟪R ((size d)⁻¹ • w),R x⟫ = _/size d
  rw [R.inner_map_map,R.inner_map_map,real_inner_smul_left]
  field_simp
  simp only [w,d,side,dot,Matrix.vec3_dotProduct,triple_zero,triple_one,triple_two]
  linear_combination (t*x 0-m*x 1)*hl

open Strong.Hinge (arc)

theorem frame (ha : Pencil.Small a) (hj : |j| = a) (t m : ℝ) (R : Portal.Rigid) :
    ∃ f : Biarc.Frame, f.base = R (triple √(1-a^2) j 0) ∧ ∀ z : ℂ,
      z ∈ arc f (curvature (Pencil.level a) j t m) ↔
      above a t m j (R.symm (stereo z)) := by
  have hl : Pencil.level a^2+j^2 = 1 := by
    rw [ha.level_sq,← sq_abs j,hj]
    ring
  obtain ⟨f,hb,hs⟩ := on_sphere hl t m R
  refine ⟨f,hb,fun z => ?_⟩
  specialize hs (R.symm (stereo z))
  rw [R.apply_symm_apply] at hs
  change 0 < f.score _ _ ↔ _
  rw [hs,div_pos_iff_of_pos_right (size_positive _),sub_pos]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer
end
