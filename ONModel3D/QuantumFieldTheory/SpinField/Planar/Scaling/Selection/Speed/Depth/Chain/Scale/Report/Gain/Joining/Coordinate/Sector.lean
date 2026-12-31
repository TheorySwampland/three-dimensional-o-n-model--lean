module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Action

/-! Compare radii within the same invariant low-energy subspace.
The inverse is taken only there. All directions orthogonal to that
subspace are discarded before changing units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Sector (W : Submodule ℝ (Hall K Δ)) (p : ℝ) : Prop where
  low : W ≤ Band (magneticExtension K) Δ p
  stable : ∀ {t : ℝ}, UnitRadius t → ∀ v ∈ W, flow (magneticExtension K) Δ t v ∈ W

namespace Sector

variable [FiniteDimensional ℝ W] (h : Sector W p) (s : Data Q K Δ)

include h s in
theorem project (ht : UnitRadius t) (v : Hall K Δ) :
    W.starProjection (flow (magneticExtension K) Δ t v) =
      flow (magneticExtension K) Δ t (W.starProjection v) := by
  have hu := W.sub_starProjection_mem_orthogonal v
  have he : flow (magneticExtension K) Δ t (v-W.starProjection v) ∈ Wᗮ := by
    refine (Submodule.mem_orthogonal _ _).mpr fun z hz => ?_
    rw [← flow_symm s.conformal s.bounded ht]
    exact (Submodule.mem_orthogonal _ _).mp hu _ (h.stable ht z hz)
  have hv := W.starProjection_apply_eq_zero_iff.mpr he
  have hx : W.starProjection v ∈ W := (W.orthogonalProjectionOnto v).property
  rw [map_sub,map_sub,Submodule.starProjection_eq_self_iff.mpr (h.stable ht _ hx)] at hv
  exact sub_eq_zero.mp hv

def action (hB : 1 < B) : Dilation W B :=
  (dilation s hB h.low (h.stable (Spherical.unit_inv hB))).some

/-- Undo the change of radius only after projection. -/
def undo (hB : 1 < B) : Hall K Δ →ₗ[ℝ] W :=
  (h.action s hB).move.symm.toLinearMap.comp
    (B^3 • W.orthogonalProjectionOnto.toLinearMap)

theorem undo_spec (hB : 1 < B) (v : Hall K Δ) :
    radial K Δ B (h.undo s hB v).val = W.starProjection v := by
  have he : (h.action s hB).move (h.undo s hB v) = B^3 • W.orthogonalProjectionOnto v :=
    (h.action s hB).move.apply_symm_apply _
  have hv := congrArg Subtype.val he
  rw [(h.action s hB).law,Submodule.coe_smul_of_tower] at hv
  exact smul_right_injective _ (pow_ne_zero _ (zero_lt_one.trans hB).ne') hv

include h s in
theorem cancel (hB : 1 < B) (u v : W) (he : radial K Δ B u.val = radial K Δ B v.val) :
    u = v := by
  refine (h.action s hB).move.injective (Subtype.ext ?_)
  rw [(h.action s hB).law,(h.action s hB).law,he]

theorem undo_zero (hB : 1 < B) (v : Hall K Δ) :
    h.undo s hB v = 0 ↔ v ∈ Wᗮ := by
  rw [← W.starProjection_apply_eq_zero_iff,← h.undo_spec s hB]
  refine ⟨fun he => ?_,fun he => h.cancel s hB _ 0 ?_⟩
  · rw [he,Submodule.coe_zero,map_zero]
  · rwa [Submodule.coe_zero,map_zero]

theorem undo_bound (hB : 1 < B) (v : Hall K Δ) :
    ‖h.undo s hB v‖ ≤ B^p * ‖v‖ := by
  have hb := zero_lt_one.trans hB
  have ht := band_lower s.conformal s.bounded (h.low (h.undo s hB v).property)
    (Spherical.unit_inv hB)
  rw [Real.inv_rpow hb.le,Real.rpow_neg hb.le,inv_inv] at ht
  change _ ≤ B^p * ‖radial K Δ B _‖ at ht
  rw [h.undo_spec] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (W.norm_starProjection_apply_le v)
    (Real.rpow_nonneg hb.le _))

theorem undo_enlarge (hb : 1 < b) (hB : 1 < B) (ht : UnitRadius t) (hr : b = B*t)
    (v : Hall K Δ) :
    h.undo s hB (flow (magneticExtension K) Δ t v) = h.undo s hb v := by
  have hmul : t*b⁻¹ = B⁻¹ := by
    rw [hr,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ ht.1.ne',one_mul]
  apply h.cancel s hB
  rw [h.undo_spec,h.project s ht,← h.undo_spec s hb,radial,radial,
    flow_mul s.conformal s.bounded ht (Spherical.unit_inv hb),hmul]

end Sector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
