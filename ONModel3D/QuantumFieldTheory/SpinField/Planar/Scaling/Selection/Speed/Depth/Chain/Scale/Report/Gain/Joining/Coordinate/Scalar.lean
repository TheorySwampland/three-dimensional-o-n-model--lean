module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reading

/-! The inverse change of radius restores the ordinary scalar
coefficient when tested against a low eigenvector. It is enough
that the projection of this observation lies in the selected sector. -/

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

open Stress.Insertion.Radial (Eigen)

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ F]

def test (e : W ≃ₗ[ℝ] F) (u : Hall K Δ) : F →L[ℝ] ℝ :=
  (innerSL ℝ u).comp (W.subtypeL.comp e.symm.toLinearMap.toContinuousLinearMap)

omit [FiniteDimensional ℝ W] in
theorem test_apply (e : W ≃ₗ[ℝ] F) (u : Hall K Δ) (z : F) :
    test e u z = ⟪(e.symm z).val,u⟫ := by
  change ⟪u,(e.symm z).val⟫ = _
  exact real_inner_comm _ _

theorem project_eq {U : Submodule ℝ (Hall K Δ)} [FiniteDimensional ℝ U]
    (hw : W ≤ U) {v : Hall K Δ} (hv : U.starProjection v ∈ W) :
    W.starProjection v = U.starProjection v := by
  have h₀ := Submodule.orthogonal_le hw (U.sub_starProjection_mem_orthogonal v)
  have h₁ := W.starProjection_apply_eq_zero_iff.mpr h₀
  rw [map_sub,Submodule.starProjection_eq_self_iff.mpr hv] at h₁
  exact sub_eq_zero.mp h₁

theorem scalar {d : ℝ} (h : Sector W p) (s : Data Q K Δ)
    [FiniteDimensional ℝ (Band (magneticExtension K) Δ p)]
    (e : W ≃ₗ[ℝ] F) (hB : 1 < B) {u v : Hall K Δ} (hu : Eigen (magneticExtension K) Δ d u)
    (hd : d ≤ p) (hv : (Band (magneticExtension K) Δ p).starProjection v ∈ W) :
    test e u (e (h.undo s hB v)) = B^d * ⟪v,u⟫ := by
  let U := Band (magneticExtension K) Δ p
  have ha : u ∈ U := Stress.Insertion.Radial.band_mono hd hu.band
  have hb := zero_lt_one.trans hB
  have he : ⟪W.starProjection v,u⟫ = ⟪v,u⟫ := by
    rw [project_eq h.low hv,U.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr ha]
  rw [← h.undo_spec s hB,radial,flow_symm s.conformal s.bounded (Spherical.unit_inv hB),
    hu _ (Spherical.unit_inv hB),real_inner_smul_right,Real.inv_rpow hb.le] at he
  rw [test_apply,e.symm_apply_apply,← he,mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hb d).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
