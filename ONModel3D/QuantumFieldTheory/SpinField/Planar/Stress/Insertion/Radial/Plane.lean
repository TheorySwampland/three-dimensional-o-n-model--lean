module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Flow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Coordinate plane rotations, with the sign of the generator Mᵢⱼ.
Angles are in radians. -/

open Matrix Real

variable {i j k : Fin 3} {n : ℕ}

def plane (i j : Fin 3) (θ : ℝ) (v : Point 2) : Point 2 :=
  v + ((cos θ-1)*v i + sin θ*v j) • axis i +
    ((cos θ-1)*v j - sin θ*v i) • axis j

def planeFrame (i j : Fin 3) (θ : ℝ) : Tensor :=
  1 + (cos θ - 1) • (single i i 1 + single j j 1) +
    sin θ • (single i j 1 - single j i 1)

theorem plane_mulVec (i j : Fin 3) (θ : ℝ) (v : Point 2) :
    (planeFrame i j θ).mulVec v = plane i j θ v := by
  rw [planeFrame,plane]
  simp only [add_mulVec,one_mulVec,smul_mulVec,sub_mulVec,single_mulVec_eq,one_mul,axis]
  module

@[simp] theorem plane_zero (i j : Fin 3) (x : Point 2) : plane i j 0 x = x := by
  simp [plane]

theorem plane_left (h : i ≠ j) (θ : ℝ) (x : Point 2) :
    plane i j θ x i = cos θ * x i + sin θ * x j := by
  simp [plane,axis,h]
  ring

theorem plane_right (h : i ≠ j) (θ : ℝ) (x : Point 2) :
    plane i j θ x j = cos θ * x j - sin θ * x i := by
  simp [plane,axis,h.symm]
  ring

theorem plane_other (hi : k ≠ i) (hj : k ≠ j) (θ : ℝ) (x : Point 2) :
    plane i j θ x k = x k := by simp [plane,axis,hi,hj]

theorem plane_add (h : i ≠ j) (α β : ℝ) (x : Point 2) :
    plane i j (α+β) x = plane i j α (plane i j β x) := by
  funext k
  by_cases hi : k = i
  · subst k
    rw [plane_left h,plane_left h,plane_left h,plane_right h,cos_add,sin_add]
    ring
  by_cases hj : k = j
  · subst k
    rw [plane_right h,plane_right h,plane_left h,plane_right h,cos_add,sin_add]
    ring
  simp only [plane_other hi hj]

theorem plane_transpose (i j : Fin 3) (θ : ℝ) :
    (planeFrame i j θ).transpose = planeFrame i j (-θ) := by
  simp only [planeFrame,transpose_add,transpose_smul,transpose_sub,transpose_one,transpose_single,
    cos_neg,sin_neg,neg_smul,← smul_neg,neg_sub]

theorem plane_orthogonal (h : i ≠ j) (θ : ℝ) :
    (planeFrame i j θ).transpose * planeFrame i j θ = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [plane_transpose,← mulVec_mulVec,plane_mulVec,plane_mulVec,← plane_add h,
    neg_add_cancel,plane_zero,one_mulVec]

theorem plane_deriv (i j : Fin 3) (v : Point 2) :
    HasDerivAt (fun θ => plane i j θ v) (v j • axis i - v i • axis j) 0 := by
  have hc := (Real.hasDerivAt_cos 0).sub_const 1
  have hs := Real.hasDerivAt_sin 0
  have h₁ := ((hc.mul_const (v i)).fun_add (hs.mul_const (v j))).smul_const (axis (d:=2) i)
  have h₂ := ((hc.mul_const (v j)).fun_sub (hs.mul_const (v i))).smul_const (axis (d:=2) j)
  unfold plane

  simpa [sub_eq_add_neg] using ((h₁.const_add v).fun_add h₂)

theorem rotation_deriv (i j : Fin 3) (x : Config 2 n) :
    HasDerivAt (fun θ => plane i j θ ∘ x) (Radial.angular x i j) 0 :=
  hasDerivAt_pi.mpr fun k => plane_deriv i j (x k)

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
