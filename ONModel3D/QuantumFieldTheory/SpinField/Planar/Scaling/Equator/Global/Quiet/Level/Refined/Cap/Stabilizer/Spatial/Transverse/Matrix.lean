module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Chart
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! An orthogonal matrix fixing the first two axes has at most one sign left. A reflection in the difference of two unit vectors exchanges them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Transverse

open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (axis)
open Stress (Tensor reflection)
open Stress.Geometry (radius_sq radius_pos reflection_apply reflection_orthogonal reflection_symm)
open Stress.WardFlux.Chart (axis_reflection axis_ne reflection_scale)
open Matrix

variable {A B : Tensor} {x y : Point 2}

theorem product (hA : Aᵀ*A = 1) (hB : Bᵀ*B = 1) :
    (A*B)ᵀ * (A*B) = 1 := by
  rw [transpose_mul,mul_assoc,← mul_assoc Aᵀ,hA,one_mul,hB]

theorem pairing (hB : Bᵀ*B = 1) (x y : Point 2) :
    (B *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,hB,one_mulVec]

theorem component (hB : Bᵀ*B = 1) {i : Fin 3} (h : B *ᵥ axis i = axis i) (y : Point 2) :
    (B *ᵥ y) i = y i := by
  have he := pairing hB (axis i) y
  rw [h] at he
  simpa [axis] using he

theorem exchange (he : x ⬝ᵥ x = y ⬝ᵥ y) (hne : x ≠ y) :
    reflection (x-y) *ᵥ x = y := by
  have hp := radius_pos (sub_ne_zero.mpr hne)
  have hh : radius (x-y)^2 = 2*((x-y) ⬝ᵥ x) := by
    rw [radius_sq,dotProduct_sub,sub_dotProduct,sub_dotProduct,dotProduct_comm x y,he]
    ring
  have h : 2/radius (x-y)^2 * ((x-y) ⬝ᵥ x) = 1 := by
    rw [div_mul_eq_mul_div,← hh,div_self (sq_pos_of_pos hp).ne']
  rw [reflection_apply,h,one_smul,sub_sub_cancel]

theorem last (hB : Bᵀ*B = 1)
    (h₀ : B *ᵥ axis 0 = axis 0) (h₁ : B *ᵥ axis 1 = axis 1) :
    B = 1 ∨ B = reflection (axis 2) := by
  let y := B *ᵥ axis 2
  have hy₀ : y 0 = 0 := (component hB h₀ _).trans (by simp [axis])
  have hy₁ : y 1 = 0 := (component hB h₁ _).trans (by simp [axis])
  have he : y = y 2 • axis 2 := by
    ext i
    fin_cases i <;> simp [axis,hy₀,hy₁]
  have ht : y ⬝ᵥ y = 1 := (pairing hB (axis 2) (axis 2)).trans (by simp [axis])
  have hs : y 2 ^ 2 = 1 := by
    rw [he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at ht
    simpa [axis,sq] using ht
  rcases sq_eq_one_iff.mp hs with h|h
  · left
    rw [h,one_smul] at he
    refine Matrix.ext_of_mulVec_single fun i => ?_
    change B *ᵥ axis i = (1:Tensor) *ᵥ axis i
    rw [one_mulVec]
    fin_cases i
    · exact h₀
    · exact h₁
    exact he
  right
  rw [h,neg_one_smul] at he
  refine Matrix.ext_of_mulVec_single fun i => ?_
  change B *ᵥ axis i = reflection (axis 2) *ᵥ axis i
  rw [axis_reflection]
  fin_cases i
  · exact h₀.trans (by simp [axis])
  · exact h₁.trans (by simp [axis])
  change y = _
  rw [he]
  simp [axis,two_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Transverse
end
