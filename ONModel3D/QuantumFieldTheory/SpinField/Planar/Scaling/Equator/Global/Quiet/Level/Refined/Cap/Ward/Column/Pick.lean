module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Column.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Column.Read
import Mathlib.Tactic.NormNum

/-! Choose the energy-three axial vector by projection, then divide
by the common area factor. The same vector accounts for all primary
readings of the row at every modular time. -/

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

open Selection.Letter.Packet.Field.Plane.Vertex (Joint)

theorem eliminate (h : Spin.Rotations U) (hx : Symmetric U x)
    (hz : ∀ v ∈ Spin.allowed s U d, ⟪x,v.val⟫ = 0) (hv : v.val ∈ U) :
    ⟪x,v.val⟫ = 0 := by
  let L := (innerSL ℝ x).toLinearMap.comp (Primary K₁ Δ d).subtype
  have he : Spin.axial U d ≤ L.ker := by
    rw [← Spin.selected s h d]
    exact Submodule.span_le.mpr fun u hu => hz u hu
  have hn : ⟪x,(piece s U d x).val⟫ = 0 := he (piece_axial s h hx d)
  rw [← piece_pair s x (piece_mem s U d x)] at hn
  rw [← piece_pair s x hv,inner_self_eq_zero.mp hn,inner_zero_left]

include s in
theorem off_degree {u : Primary K₁ Δ 3} (hd : d ≠ 3) :
    ⟪u.val,v.val⟫ = 0 := by
  have ht : UnitRadius (1/2:ℝ) := by constructor <;> norm_num
  have he := flow_symm s.geometry.conformal s.geometry.bounded ht v.val u.val
  rw [v.property.1 _ ht,u.property.1 _ ht,real_inner_smul_left,real_inner_smul_right] at he
  rw [real_inner_comm]
  by_contra hn
  exact hd ((Real.rpow_right_inj ht.1 (by norm_num)).mp (mul_right_cancel₀ hn he))

def choose (j : Joint Q) (k : ℝ) {u : Primary K₁ Δ 3} (hu : u ∈ Spin.axial U 3) :
    Component Q Δ where
  system := s
  joint := j
  vector := k • u.val
  eigen t ht := by rw [map_smul,u.property.1 _ ht,smul_comm]
  lowest i f := by rw [real_inner_smul_left,u.property.2 i f,mul_zero]
  fixed B hB he := by rw [map_smul,(Spin.mem_axial.mp hu).2.1 B hB he]

theorem matched (j : Joint Q) (h : Spin.Rotations U)
    (hs : Symmetric U (w 0))
    (ht : ∀ t d, ∀ v : Primary K₁ Δ d, v.val ∈ U → ⟪w t,v.val⟫ = ⟪w 0,v.val⟫)
    (hz : ∀ d, d ≠ 3 → ∀ v ∈ Spin.allowed s U d, ⟪w 0,v.val⟫ = 0)
    (z : ℂ) {D : ℝ} (hD : 0 < D) {r R : Spacing} (hr : r.val + D ≤ R.val) :
    let T := choose s j (-mass z D R)⁻¹ (piece_axial s h hs 3)
    ∀ t d, ∀ v : Primary K₁ Δ d, v.val ∈ U →
      ⟪w t,v.val⟫ = ⟪Port.column T z D r R,v.val⟫ := by
  let k := (-mass z D R)⁻¹
  intro T t d v hv
  rw [ht t d v hv,read T v z hr]
  change _ = -mass z D R * ⟪k • (piece s U 3 (w 0)).val,v.val⟫
  rw [real_inner_smul_left,mul_inv_cancel_left₀ (neg_ne_zero.mpr (mass_pos z hD R).ne')]
  by_cases hd : d = 3
  · subst d
    exact (piece_pair s _ hv).symm
  rw [off_degree s hd,eliminate s h hs (hz d hd) hv]

theorem pick (j : Joint Q) (h : Spin.Rotations U)
    (hs : Symmetric U (w 0))
    (ht : ∀ t d, ∀ v : Primary K₁ Δ d, v.val ∈ U → ⟪w t,v.val⟫ = ⟪w 0,v.val⟫)
    (hz : ∀ d, d ≠ 3 → ∀ v ∈ Spin.allowed s U d, ⟪w 0,v.val⟫ = 0)
    (z : ℂ) {D : ℝ} (hD : 0 < D) {r R : Spacing} (hr : r.val + D ≤ R.val) :
    ∃ T : Component Q Δ, T.vector ∈ U ∧ ∀ t d, ∀ v : Primary K₁ Δ d, v.val ∈ U →
      ⟪w t,v.val⟫ = ⟪Port.column T z D r R,v.val⟫ := by
  let k := (-mass z D R)⁻¹
  let T := choose s j k (piece_axial s h hs 3)
  exact ⟨T,U.smul_mem k (piece_mem s U 3 _),matched s j h hs ht hz z hD hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Column
end
