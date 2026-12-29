module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Action

/-! A whole-plane unitary that relabels atoms conjugates their finite digit matrices. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Row)
open Light.Plane (Whole atom)
open NonGaussian (betaChi)
open Recovery.Plane.Cone.Position (entry_relabel unit_entry)
open Recovery.Plane.Sheet.Mirror.MatrixAction (action action_sum action_unique)
open Finset
open scoped ComplexInnerProductSpace Matrix.Norms.L2Operator

attribute [local irreducible] action Light.Edge.digit

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {s : Finset Bit} (e : Equiv.Perm Bit) (he : CylinderInvariant (data ν) e)
    (U : Whole ν ≃ₗᵢ[ℂ] Whole ν)
    (hU : ∀ {t : Finset Bit} (x : Row t), U (atom ν x) = atom ν (relabel e t x))

private theorem coe_motion_inv :
    (↑U : Whole ν →L[ℂ] Whole ν) * (↑U.symm : Whole ν →L[ℂ] Whole ν) = 1 := by
  apply ContinuousLinearMap.ext
  exact U.apply_symm_apply

include he hU in
private theorem unit_relabel (x y : Row s) :
    (↑U : Whole ν →L[ℂ] Whole ν) * action hν (Matrix.single x y 1) =
      action hν (Matrix.single (relabel e s x) (relabel e s y) 1) *
        (↑U : Whole ν →L[ℂ] Whole ν) := by
  let L := action hν (Matrix.single x y 1)
  let R := action hν (Matrix.single (relabel e s x) (relabel e s y) 1)
  have hinner (a b : Whole ν) : ⟪a, U.symm b⟫ = ⟪U a, b⟫ := by
    simpa only [U.apply_symm_apply] using (U.inner_map_map a (U.symm b)).symm
  have hLR : L = (↑U.symm : Whole ν →L[ℂ] Whole ν) * (R * (↑U : Whole ν →L[ℂ] Whole ν)) := by
    apply Recovery.Plane.Cone.Position.ext ν s
    intro t hd a b
    have hs : s ⊆ s ∪ t := subset_union_left
    have ht : t ⊆ s ∪ t := subset_union_right
    change ⟪atom ν a, L (atom ν b)⟫ = ⟪atom ν a, U.symm (R (U (atom ν b)))⟫
    rw [hinner, hU, hU]
    change ⟪atom ν a, action hν (Matrix.single x y 1) (atom ν b)⟫ =
      ⟪atom ν (relabel e (s ∪ t) a), action hν
        (Matrix.single (relabel e s x) (relabel e s y) 1) (atom ν (relabel e (s ∪ t) b))⟫
    rw [unit_entry hν hs ht hd rfl, unit_entry hν
      (map_subset_map.mpr hs) (map_subset_map.mpr ht)
      ((disjoint_map e.toEmbedding).mpr hd) (map_union s t).symm]
    exact (entry_relabel e he hs ht x y a b).symm
  change (↑U : Whole ν →L[ℂ] Whole ν) * L = R * (↑U : Whole ν →L[ℂ] Whole ν)
  rw [hLR, ← mul_assoc, coe_motion_inv U, one_mul]

include he hU in
private theorem action_relabel (M : Matrix (Row s) (Row s) ℂ) :
    (↑U : Whole ν →L[ℂ] Whole ν) * action hν M =
      action hν (Matrix.reindex (relabel e s) (relabel e s) M) *
        (↑U : Whole ν →L[ℂ] Whole ν) := by
  classical
  let r := relabel e s
  rw [action_sum hν M, action_sum hν (Matrix.reindex _ _ M)]
  apply ContinuousLinearMap.ext
  intro v
  simp only [mul_apply_eq_comp, sum_apply, smul_apply, map_sum, map_smul]
  rw [← Equiv.sum_comp r]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp r]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hm : Matrix.reindex r r M (r x) (r y) = M x y := by
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hm]
  exact congrArg (fun A : Whole ν →L[ℂ] Whole ν => M x y • A v) (unit_relabel hν e he U hU x y)

include he hU in
theorem digit_relabel (M : Matrix (Row s) (Row s) ℂ) :
    (↑U : Whole ν →L[ℂ] Whole ν) * Light.Edge.digit hν s M * (↑U.symm : Whole ν →L[ℂ] Whole ν) =
      Light.Edge.digit hν (s.map e.toEmbedding) (Matrix.reindex (relabel e s) (relabel e s) M) := by
  rw [action_unique hν M _ (Light.Edge.digit_strong hν _ M),
    action_unique hν _ _ (Light.Edge.digit_strong hν _ (Matrix.reindex _ _ M)),
    action_relabel hν e he U hU, mul_assoc, coe_motion_inv U, mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry
end
