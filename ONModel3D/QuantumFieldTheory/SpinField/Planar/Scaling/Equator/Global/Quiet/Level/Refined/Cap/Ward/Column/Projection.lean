module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Axial
import Mathlib.Tactic.Ring

/-! Represent the primary readings of an ambient magnetic vector on
one chosen sector. Weak symmetry on primary tests forces the same
symmetry on the representing vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Column

open Critical
open QFTInfra.CFT (axis)
open Stress.Insertion.Radial (Primary Eigen spatial spatial_inner UnitRadius flow flow_symm)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : System Q Δ)
    {U : Submodule ℝ (space Q Δ)} {x : space Q Δ} {w : ℝ → space Q Δ}
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
variable {v : Primary (Stress.magneticExtension (normalizedKernel Q)) Δ d}

def sector (U : Submodule ℝ (space Q Δ)) (d : ℝ) := Primary K₁ Δ d ⊓ U

include s in
theorem finite (U : Submodule ℝ (space Q Δ)) (d : ℝ) :
    FiniteDimensional ℝ (sector U d) := by
  let _ := Spin.finite s d
  exact Submodule.finiteDimensional_of_le (S₂ := Primary K₁ Δ d) inf_le_left

def piece (U : Submodule ℝ (space Q Δ)) (d : ℝ) (x : space Q Δ) : Primary K₁ Δ d :=
  let _ := finite s U d
  ⟨_,((sector U d).starProjection_apply_mem x).1⟩

theorem piece_mem (U : Submodule ℝ (space Q Δ)) (d : ℝ) (x : space Q Δ) :
    (piece s U d x).val ∈ U := by
  let _ := finite s U d
  exact ((sector U d).starProjection_apply_mem x).2

theorem piece_pair (x : space Q Δ) (hv : v.val ∈ U) :
    ⟪(piece s U d x).val,v.val⟫ = ⟪x,v.val⟫ := by
  let _ := finite s U d
  have h := (sector U d).starProjection_inner_eq_zero x v.val ⟨v.property,hv⟩
  rw [inner_sub_left] at h
  exact (sub_eq_zero.mp h).symm

def Symmetric (U : Submodule ℝ (space Q Δ)) (x : space Q Δ) : Prop :=
  ∀ d, ∀ v : Primary K₁ Δ d, v.val ∈ U →
    ∀ B : Stress.Tensor, B.transpose * B = 1 → (B.mulVec (axis 0) = axis 0 ∨ B = -1) →
      ⟪x,spatial K₁ Δ B v.val⟫ = ⟪x,v.val⟫

theorem piece_fixed (h : Spin.Rotations U) (hx : Symmetric U x) (d : ℝ)
    {B : Stress.Tensor} (hB : B.transpose * B = 1)
    (hf : B.mulVec (axis 0) = axis 0 ∨ B = -1) :
    spatial K₁ Δ B (piece s U d x).val = (piece s U d x).val := by
  let u := piece s U d x
  let y := spatial K₁ Δ B u.val
  have hu : u.val ∈ U := piece_mem s U d x
  have hy : y ∈ U := h B hB _ hu
  have he : ⟪u.val,y⟫ = ⟪u.val,u.val⟫ := by
    exact (piece_pair s (v := Spin.frame s hB u) x hy).trans
      ((hx d u hu B hB hf).trans (piece_pair s (v := u) x hu).symm)
  have hi : ⟪y,y⟫ = ⟪u.val,u.val⟫ := spatial_inner s.geometry.conformal hB _ _
  apply sub_eq_zero.mp
  refine inner_self_eq_zero.mp (show ⟪y-u.val,y-u.val⟫ = 0 from ?_)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,hi,real_inner_comm u.val y,he]
  ring

theorem piece_axial (h : Spin.Rotations U) (hx : Symmetric U x) (d : ℝ) :
    piece s U d x ∈ Spin.axial U d :=
  Spin.mem_axial.mpr ⟨piece_mem s _ _ _,fun _ hB he => piece_fixed s h hx d hB (.inl he),
    piece_fixed s h hx d (by simp) (.inr rfl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Column
end
