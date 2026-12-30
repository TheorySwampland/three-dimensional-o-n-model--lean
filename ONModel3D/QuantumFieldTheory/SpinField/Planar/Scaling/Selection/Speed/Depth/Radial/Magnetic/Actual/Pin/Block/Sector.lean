module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop.Reduced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Setup

/-! Restrict the symmetric block operator to states orthogonal to
the vacuum. Projection onto the invariant energy-three eigenspace
is exactly conserved on this space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Block

open Critical MeasureTheory Stress
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixed fixed_closed fixedEigen fixedEigen_finite
  average_mem mem_eigen)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Shear.Positive (vacuum)
open Chain.Scale.Report.Gain.Carrier.Spin (vacuum_fixed)
open Chain.Scale.Report.Gain.Carrier.Recursion.Hop
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)
    {ν : Collision.State} (a : Annulus.Symmetry.Physical.Sample ν (normalizedKernel Q))
    (h : Joint Q) (hΔ : 1/2 < Δ) (hm : 8 ≤ width m)

local notation "X" => fixedEigen v.system v.orthogonal 3
local notation "Z" => vacuum (normalizedKernel Q) Δ

def sector : Submodule ℝ (space Q Δ) :=
  fixed v.system v.orthogonal ⊓ (innerSL ℝ Z).toLinearMap.ker

theorem mem_sector {x : space Q Δ} :
    x ∈ sector v ↔ x ∈ fixed v.system v.orthogonal ∧ ⟪Z,x⟫ = 0 := Iff.rfl

theorem complete : CompleteSpace (sector v) := by
  have hc : IsClosed (sector v : Set (space Q Δ)) :=
    (fixed_closed v.system v.orthogonal).inter (innerSL ℝ Z).isClosed_ker
  exact hc.completeSpace_coe

def hop : sector v →L[ℝ] sector v :=
  ((evenHop v.system h v.orthogonal hm).comp (sector v).subtypeL).codRestrict _ fun x =>
    (mem_sector v).mpr ⟨evenHop_mem v.system h v.orthogonal hm _,
      evenHop_center v.system h v.orthogonal a hΔ hm (vacuum_fixed v.system v.orthogonal)
        ((mem_sector v).mp x.property).2⟩

theorem hop_apply (x : sector v) :
    (hop v a h hΔ hm x).val = evenHop v.system h v.orthogonal hm x.val := by
  rw [hop,ContinuousLinearMap.coe_codRestrict_apply,ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]

def embed : X →L[ℝ] sector v :=
  (X).subtypeL.codRestrict _ fun x => (mem_sector v).mpr
    ⟨x.property.2,(real_inner_comm _ _).trans (Low.distinct (v := v) (by norm_num)
      (vacuum_fixed v.system v.orthogonal) x.property)⟩

def project : sector v →L[ℝ] X :=
  let _ := fixedEigen_finite v.system v.orthogonal 3
  (X).orthogonalProjectionOnto.comp (sector v).subtypeL

theorem project_embed (x : X) : project v (embed v x) = x := by
  have := fixedEigen_finite v.system v.orthogonal 3
  exact (X).orthogonalProjectionOnto_mem_subspace_eq_self x

theorem project_zero (x : sector v) : project v x = 0 ↔ ∀ u ∈ X, ⟪u,x.val⟫ = 0 := by
  have := fixedEigen_finite v.system v.orthogonal 3
  rw [project,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,
    Submodule.orthogonalProjectionOnto_eq_zero_iff,Submodule.mem_orthogonal]

theorem project_hop (x : sector v) : project v (hop v a h hΔ hm x) = project v x := by
  rw [← sub_eq_zero,← map_sub,project_zero]
  intro u hu
  change ⟪u,(hop v a h hΔ hm x).val - x.val⟫ = 0
  rw [hop_apply,inner_sub_right,evenHop_read v.system h v.orthogonal a hΔ hm le_rfl hu,
    sub_self,Real.rpow_zero,one_mul,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Block
end
