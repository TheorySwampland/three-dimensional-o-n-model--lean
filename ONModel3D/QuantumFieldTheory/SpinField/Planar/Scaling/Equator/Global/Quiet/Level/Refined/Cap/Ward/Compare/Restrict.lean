module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Adjoint

/-! It suffices to test the raising equation inside the same physical
sector. Its projection reduces heat and preserves every energy band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Compare

open Critical Filter Set
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Good Eigen Primary state Regular Band raised lowered flow
  transverse_bound band_mono band_lowers band_invariant Lowers lowered_adjoint flow_symm)
open Conserved.Visibility (monochrome)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ a p : ℝ} (s : Radial.System Q Δ) (j : Vertex.Joint Q)
    {x v : space Q Δ} {U : Submodule ℝ (space Q Δ)}
    {w η : ℝ → space Q Δ}
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "E" => space Q Δ

open Thermal.Infrared.Energy (band_map commute_projection)

include s in
theorem restrict_raise (hU : Descendant.Heat U) (hm : U = monochrome Q Δ)
    (ha : Regular a) (i : Fin 3) (hx : x ∈ U)
    (h : ∀ v ∈ U, v ∈ Band K₁ Δ p → ⟪x,raised K₁ Δ ha.radius i v⟫ = 0)
    (hv : v ∈ Band K₁ Δ p) : ⟪x,raised K₁ Δ ha.radius i v⟫ = 0 := by
  let _ : CompleteSpace U := hU.1.completeSpace_coe
  have hp : U.starProjection v ∈ Band K₁ Δ p :=
    band_map U.starProjection (fun t ht y => (commute_projection _ _
      (flow_symm s.geometry.conformal s.geometry.bounded ht) (hU.2 t ht) (hU.2 t ht) y).symm) hv
  have hl : lowered K₁ Δ ha.radius i x ∈ U := by
    rw [hm] at hx ⊢
    exact lower_mem s ha i hx
  have he := U.starProjection_inner_eq_zero v _ hl
  rw [inner_sub_left,Shift.paired s ha,Shift.paired s ha,
    h _ (U.starProjection_apply_mem v) hp,mul_zero,sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_left ha.radius.1.ne'

include s in
theorem restrict_equation (hU : Descendant.Heat U) (hm : U = monochrome Q Δ)
    (ha : Regular a) (i : Fin 3) (hx : x ∈ U) (k : ℝ)
    (h₀ : ∀ v ∈ Band K₁ Δ p, ⟪x,v⟫ = 0)
    (h : ∀ v ∈ U, v ∈ Band K₁ Δ p →
      ⟪x,raised K₁ Δ ha.radius i v⟫ = k * ⟪x,lowered K₁ Δ ha.radius i v⟫)
    (hv : v ∈ Band K₁ Δ p) : ⟪x,raised K₁ Δ ha.radius i v⟫ = 0 := by
  refine restrict_raise s hU hm ha i hx ?_ hv
  intro y hy hb
  rw [h y hy hb,h₀ _ (lower_band s ha i hb),mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Compare
end
