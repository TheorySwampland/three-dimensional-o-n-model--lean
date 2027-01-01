module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Column.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Column.Pure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shear

/-! After excluding the energy-three scalar, the same calibrated
representative has spin two. Thus its first transverse derivatives
satisfy the exact conservation relation. -/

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
open Stress.Insertion.Radial (angles)
local notation "A" => angles s.geometry.conformal s.geometry.bounded 3

theorem choose_shear (j : Joint Q) (k : ℝ) {u : Primary K₁ Δ 3}
    (hu : u ∈ Spin.axial U 3) (hc : (A).C u = (6:ℝ) • u) :
    (choose s j k hu).Shear := by
  change (A).C (k • u) = (6:ℝ) • (k • u)
  rw [← Spin.casimir_apply,map_smul,Spin.casimir_apply,hc,smul_comm]

theorem pick_shear (j : Joint Q) (h : Spin.Rotations U)
    (hs : Symmetric U (w 0))
    (ht : ∀ t d, ∀ v : Primary K₁ Δ d, v.val ∈ U → ⟪w t,v.val⟫ = ⟪w 0,v.val⟫)
    (hz : ∀ d, d ≠ 3 → ∀ v ∈ Spin.allowed s U d, ⟪w 0,v.val⟫ = 0)
    (h₀ : ∀ v ∈ Spin.axial U 3, (A).C v = 0 → ⟪w 0,v.val⟫ = 0)
    (z : ℂ) {D : ℝ} (hD : 0 < D) {r R : Spacing} (hr : r.val + D ≤ R.val) :
    ∃ T : Component Q Δ, T.vector ∈ U ∧ T.Shear ∧ ∀ t d, ∀ v : Primary K₁ Δ d, v.val ∈ U →
      ⟪w t,v.val⟫ = ⟪Port.column T z D r R,v.val⟫ := by
  have he := piece_axial s h hs 3
  have hc := pure s h he (fun v hv hC =>
    (piece_pair s (v := v) (w 0) (Spin.mem_axial.mp hv).1).trans (h₀ v hv hC))
  let k := (-mass z D R)⁻¹
  let T := choose s j k he
  exact ⟨T,U.smul_mem k (piece_mem s U 3 _),choose_shear s j k he hc,
    matched s j h hs ht hz z hD hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Column
end
