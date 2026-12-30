module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Action

/-! An atom relabeling conjugates the full action of finite digit matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Row)
open Light.Plane (atom)
open Recovery.Plane.Cone.Position (entry_relabel)
open Cone.Position (action action_sum unit_entry)
open Finset
open scoped ComplexInnerProductSpace Matrix.Norms.L2Operator

attribute [local irreducible] Edge.digit

variable (β : Band)
    {s : Finset Bit} (e : Equiv.Perm Bit) (he : CylinderInvariant (data (XY.freeState β)) e)
    (U : Whole β ≃ₗᵢ[ℂ] Whole β)
    (hU : ∀ {t : Finset Bit} (x : Row t), U (atom (XY.freeState β) x) = atom (XY.freeState β) (relabel e t x))

private theorem coe_motion_inv :
    (↑U : Whole β →L[ℂ] Whole β) * (↑U.symm : Whole β →L[ℂ] Whole β) = 1 := by
  apply ContinuousLinearMap.ext
  exact U.apply_symm_apply

include he hU in
private theorem unit_relabel (x y : Row s) :
    (↑U : Whole β →L[ℂ] Whole β) * action β (Matrix.single x y 1) =
      action β (Matrix.single (relabel e s x) (relabel e s y) 1) *
        (↑U : Whole β →L[ℂ] Whole β) := by
  let L := action β (Matrix.single x y 1)
  let R := action β (Matrix.single (relabel e s x) (relabel e s y) 1)
  have hinner (a b : Whole β) : ⟪a, U.symm b⟫ = ⟪U a, b⟫ := by
    simpa only [U.apply_symm_apply] using (U.inner_map_map a (U.symm b)).symm
  have hLR : L = (↑U.symm : Whole β →L[ℂ] Whole β) * (R * (↑U : Whole β →L[ℂ] Whole β)) := by
    apply Recovery.Plane.Cone.Position.ext (XY.freeState β) s
    intro t hd a b
    have hs : s ⊆ s ∪ t := subset_union_left
    have ht : t ⊆ s ∪ t := subset_union_right
    change ⟪atom (XY.freeState β) a, L (atom (XY.freeState β) b)⟫ = ⟪atom (XY.freeState β) a, U.symm (R (U (atom (XY.freeState β) b)))⟫
    rw [hinner, hU, hU]
    change ⟪atom (XY.freeState β) a, action β (Matrix.single x y 1) (atom (XY.freeState β) b)⟫ =
      ⟪atom (XY.freeState β) (relabel e (s ∪ t) a), action β
        (Matrix.single (relabel e s x) (relabel e s y) 1) (atom (XY.freeState β) (relabel e (s ∪ t) b))⟫
    rw [unit_entry β hs ht hd rfl, unit_entry β
      (map_subset_map.mpr hs) (map_subset_map.mpr ht)
      ((disjoint_map e.toEmbedding).mpr hd) (map_union s t).symm]
    exact (entry_relabel e he hs ht x y a b).symm
  change (↑U : Whole β →L[ℂ] Whole β) * L = R * (↑U : Whole β →L[ℂ] Whole β)
  rw [hLR, ← mul_assoc, coe_motion_inv β U, one_mul]

include he hU in
private theorem action_relabel (M : Matrix (Row s) (Row s) ℂ) :
    (↑U : Whole β →L[ℂ] Whole β) * action β M =
      action β (Matrix.reindex (relabel e s) (relabel e s) M) *
        (↑U : Whole β →L[ℂ] Whole β) := by
  classical
  let r := relabel e s
  rw [action_sum β M, action_sum β (Matrix.reindex _ _ M)]
  apply ContinuousLinearMap.ext
  intro v
  simp only [mul_apply_eq_comp, sum_apply, _root_.smul_apply, map_sum, map_smul]
  rw [← Equiv.sum_comp r]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp r]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hm : Matrix.reindex r r M (r x) (r y) = M x y := by
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hm]
  exact congrArg (fun A : Whole β →L[ℂ] Whole β => M x y • A v) (unit_relabel β e he U hU x y)

include he hU in
theorem digit_relabel (M : Matrix (Row s) (Row s) ℂ) :
    (↑U : Whole β →L[ℂ] Whole β) * Edge.digit β s M * (↑U.symm : Whole β →L[ℂ] Whole β) =
      Edge.digit β (s.map e.toEmbedding) (Matrix.reindex (relabel e s) (relabel e s) M) := by
  change (↑U : Whole β →L[ℂ] Whole β) * action β M * (↑U.symm : Whole β →L[ℂ] Whole β) =
    action β (Matrix.reindex (relabel e s) (relabel e s) M)
  rw [action_relabel β e he U hU, mul_assoc, coe_motion_inv β U, mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry
end
