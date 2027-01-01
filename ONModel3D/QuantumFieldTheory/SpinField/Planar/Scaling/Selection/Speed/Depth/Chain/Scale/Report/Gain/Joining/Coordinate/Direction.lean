module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Basis

/-! A table agreeing with one pure radial mode has an exact
normalized reading in each stable subspace of the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Stress.Multiple.Expansion (Mode modes)

namespace Sector

variable [FiniteDimensional ℝ W] {u w : Hall K Δ} {d : ℝ}

theorem direction (h : Sector W p) (s : Data Q K Δ) (hB : 1 < B)
    (hw : Mode (magneticExtension K) Δ d w)
    (hu : u - w ∈ (Band (magneticExtension K) Δ p)ᗮ) :
    h.undo s hB u = B^d • W.orthogonalProjectionOnto w := by
  have hp := zero_lt_one.trans hB
  have he := W.starProjection_apply_eq_zero_iff.mpr (Submodule.orthogonal_le h.low hu)
  rw [map_sub,sub_eq_zero] at he
  apply h.cancel s hB
  rw [h.undo_spec,he,Submodule.coe_smul_of_tower,map_smul]
  change _ = B^d • flow (magneticExtension K) Δ B⁻¹ (W.starProjection w)
  rw [← h.project s (Spherical.unit_inv hB),hw _ (Spherical.unit_inv hB),map_smul,
    Real.inv_rpow hp.le,smul_inv_smul₀ (Real.rpow_pos_of_pos hp d).ne']

theorem span (h : Sector W p) (s : Data Q K Δ) (e : W ≃ₗ[ℝ] F)
    (hf : FiniteDimensional ℝ (Band (magneticExtension K) Δ p))
    {U : Submodule ℝ F}
    (hu : ∀ i, e (W.orthogonalProjectionOnto ((modes s.conformal s.bounded hf).basis i).val) ∈ U) :
    U = ⊤ := by
  let H := Band (magneticExtension K) Δ p
  let b := (modes s.conformal s.bounded hf).basis
  refine top_unique ?_
  intro z _
  let x : H := ⟨(e.symm z).val,h.low (e.symm z).property⟩
  have ht : ∑ i, b.repr x i • (b i).val = (e.symm z).val := by
    simpa only [map_sum,map_smul,Submodule.subtype_apply] using!
      congrArg H.subtype (b.sum_repr x)
  have hz : e (W.orthogonalProjectionOnto (e.symm z).val) = z := by
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,e.apply_symm_apply]
  rw [← hz,← ht,map_sum,map_sum]
  refine U.sum_mem fun i _ => ?_
  rw [map_smul,map_smul]
  exact U.smul_mem _ (hu i)

end Sector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
