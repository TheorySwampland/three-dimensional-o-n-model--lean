module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Selection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! An even axial energy-three primary orthogonal to the scalar
subspace has spin two, even when that spin occurs with multiplicity. -/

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

open Stress.Insertion.Radial (angles)

variable {u : Primary (Stress.magneticExtension (normalizedKernel Q)) Δ 3}
local notation "A" => angles s.geometry.conformal s.geometry.bounded 3

theorem pure (h : Spin.Rotations U) (hu : u ∈ Spin.axial U 3)
    (h₀ : ∀ v ∈ Spin.axial U 3, (A).C v = 0 → ⟪u,v⟫ = 0) :
    (A).C u = (6:ℝ) • u := by
  let y := (A).C u - (6:ℝ) • u
  have hy : y ∈ Spin.axial U 3 := (Spin.axial U 3).sub_mem
    (Spin.axial_C s h hu) ((Spin.axial U 3).smul_mem _ hu)
  have he : Spin.axial U 3 ≤ (innerSL ℝ y).ker := by
    rw [← Spin.selected s h 3]
    refine Submodule.span_le.mpr ?_
    rintro v ⟨hv,_,m,hm,hl⟩
    change ⟪(A).C u - (6:ℝ) • u,v⟫ = 0
    have hs : ⟪(A).C u,v⟫ = ⟪u,(A).C v⟫ := Spin.symmetric (A) u v
    rw [inner_sub_left,hs,real_inner_smul_left u v 6]
    rcases hl with rfl|⟨h₂,h₃⟩
    · have hc : (A).C v = 0 := by simpa using hm
      rw [hc,inner_zero_right,h₀ v hv hc,mul_zero,sub_zero]
    have hle : (m:ℝ) ≤ 2 := by linarith only [h₃]
    have hm' : m ≤ 2 := by exact_mod_cast hle
    have hm₂ := le_antisymm hm' h₂
    rw [hm,real_inner_smul_right u v,hm₂]
    norm_num
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (show ⟪y,y⟫ = 0 from he hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Column
end
