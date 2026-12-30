module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Fiber
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! Countability follows from finite-dimensional energy bands and the
orthogonality of the ground vectors in distinct components. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Selection.Threshold (Fiber band level_le_band)
open scoped InnerProductSpace

theorem finite_charges (P : Fiber) (L : ℝ) : {χ | P.bottom χ ≤ L}.Finite := by
  let B := {χ | P.bottom χ ≤ L}
  let v (i : B) : band P.heat L := ⟨P.ground i.val,level_le_band i.property (P.eigen i.val)⟩
  have ho : Orthonormal ℝ v := by
    refine ⟨fun i => P.unit i.val,?_⟩
    intro i j hij
    change ⟪P.ground i.val,P.ground j.val⟫_ℝ = 0
    rw [← P.pairing,P.other _ _ (fun h => hij (Subtype.ext h)),inner_zero_left]
  let : Finite B := ho.linearIndependent.finite
  exact Set.toFinite B

theorem countable_charges (P : Fiber) : Countable P.Charge := by
  refine Set.countable_univ_iff.mp ((Set.countable_iUnion
    (fun n : ℕ => (finite_charges P n).countable)).mono ?_)
  intro χ _
  obtain ⟨n,hn⟩ := exists_nat_gt (P.bottom χ)
  exact Set.mem_iUnion.mpr ⟨n,hn.le⟩

theorem countable_labels {Γ : Type*} [Zero Γ] (P : Fiber)
    (f : {k : Γ // k ≠ 0} → P.Charge) (hf : Function.Injective f) : Countable Γ := by
  let : Countable P.Charge := countable_charges P
  have h : {k : Γ | k ≠ 0}.Countable := Set.countable_coe_iff.mp (Function.Injective.countable hf)
  refine Set.countable_univ_iff.mp ((h.insert 0).mono ?_)
  intro k _
  exact Set.mem_insert_iff.mpr (eq_or_ne k 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
