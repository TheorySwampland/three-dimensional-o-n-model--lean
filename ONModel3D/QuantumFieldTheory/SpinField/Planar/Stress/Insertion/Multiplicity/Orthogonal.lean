module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Family

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open scoped InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Testing orthogonality of two spin-two copies on one shear entry.
The skew infinitesimal rotations propagate it to the full tensors. -/

open StressTensor.Unitarity
open Stress.Visible.Spin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Angular E} {T W : Family E} {x : E}

def Perpendicular (x : E) (W : Family E) : Prop :=
  ∀ i j, ⟪x,W i j⟫_ℝ = 0

def Orthogonal (T W : Family E) : Prop := ∀ i j, Perpendicular (T i j) W

theorem Perpendicular.action_zero (h : Perpendicular x W) (a b i j : Fin 3) :
    ⟪x,action W a b i j⟫_ℝ = 0 := by
  unfold action
  split_ifs <;> simp only [inner_sub_right,inner_add_right,h _ _,inner_zero_right,
    sub_zero,add_zero]

theorem Perpendicular.X (h : Perpendicular x W) (hw : Covariant A W) :
    Perpendicular (A.X x) W := by
  intro i j
  rw [A.skewX,hw.X,h.action_zero,neg_zero]

theorem Perpendicular.Y (h : Perpendicular x W) (hw : Covariant A W) :
    Perpendicular (A.Y x) W := by
  intro i j
  rw [A.skewY,hw.Y,h.action_zero,neg_zero]

theorem Perpendicular.Z (h : Perpendicular x W) (hw : Covariant A W) :
    Perpendicular (A.Z x) W := by
  intro i j
  rw [A.skewZ,hw.Z,h.action_zero,neg_zero]

private theorem diagonal₀ (ht : Covariant A T) (hw : Covariant A W) :
    ⟪T 0 1,W 0 0⟫_ℝ = 0 := by
  have h := A.skewZ (T 0 2) (W 0 0)
  rw [ht.Z,hw.Z] at h
  simpa [action] using h

private theorem diagonal₁ (ht : Covariant A T) (hw : Covariant A W) :
    ⟪T 0 1,W 1 1⟫_ℝ = 0 := by
  have h := A.skewY (T 2 1) (W 1 1)
  rw [ht.Y,hw.Y] at h
  simpa [action] using h

private theorem square_X (ht : Covariant A T) :
    A.X (A.X (T 0 1)) = (-4:ℝ) • (T 0 1) := by
  rw [ht.X]
  simp [action,ht.X,ht.symmetric 1 0]
  module

private theorem off_diagonal (ht : Covariant A T) (hw : Covariant A W) (i : Fin 3)
    (hi : i ≠ 2) : ⟪T 0 1,W i 2⟫_ℝ = 0 := by
  have h : A.X (A.X (W i 2)) = -W i 2 := by
    fin_cases i <;> simp [hw.X,action] at *
  have he := A.skewX (A.X (T 0 1)) (W i 2)
  rw [square_X ht,A.skewX,h,real_inner_smul_left,inner_neg_right] at he
  linarith only [he]

theorem shear_perpendicular (ht : Covariant A T) (hw : Covariant A W)
    (he : ⟪T 0 1,W 0 1⟫_ℝ = 0) : Perpendicular (T 0 1) W := by
  have h₀ := diagonal₀ ht hw
  have h₁ := diagonal₁ ht hw
  have h₂ : ⟪T 0 1,W 2 2⟫_ℝ = 0 := by
    have h := congrArg (fun u => ⟪T 0 1,u⟫_ℝ) hw.traceless
    simpa only [Fin.sum_univ_three,inner_add_right,h₀,h₁,zero_add,inner_zero_right] using h
  have h₃ := off_diagonal ht hw 0 (by decide)
  have h₄ := off_diagonal ht hw 1 (by decide)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h₀,h₁,h₂,h₃,h₄,he,
    hw.symmetric 1 0,hw.symmetric 2 0,hw.symmetric 2 1]

theorem orthogonal_of_shear (ht : Covariant A T) (hw : Covariant A W)
    (he : ⟪T 0 1,W 0 1⟫_ℝ = 0) : Orthogonal T W := by
  have h := shear_perpendicular ht hw he
  have h₀ : Perpendicular (T 0 2) W := by
    simpa [ht.Z,action] using h.Z hw
  have h₁ : Perpendicular (T 1 2) W := by
    simpa [ht.Y,action,ht.symmetric 2 1] using h.Y hw
  have hd : Perpendicular (T 1 1 - T 0 0) W := by
    simpa [ht.X,action,sub_eq_add_neg] using h.X hw
  have hf : Perpendicular (T 2 2 - T 0 0) W := by
    simpa [ht.Y,action,sub_eq_add_neg] using h₀.Y hw
  intro i j k l
  have ht' := congrArg (fun u => ⟪u,W k l⟫_ℝ) ht.traceless
  simp only [Fin.sum_univ_three,inner_add_left,inner_zero_left] at ht'
  have hd' := hd k l
  have hf' := hf k l
  rw [inner_sub_left] at hd' hf'
  fin_cases i <;> fin_cases j <;>
    simp [h k l,h₀ k l,h₁ k l,ht.symmetric 1 0,ht.symmetric 2 0,ht.symmetric 2 1] <;>
    linarith only [hd',hf',ht']

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
