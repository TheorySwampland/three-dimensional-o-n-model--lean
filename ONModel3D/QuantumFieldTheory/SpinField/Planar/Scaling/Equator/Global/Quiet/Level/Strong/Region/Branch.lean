module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Region.Projection
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Splitting a layer into two blocks transports the square-root state
to its amplitude matrix. The local expectation uses the reduced state
on the first block. After displaying the second block, the first
block carries the conditional square-root state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Region

open Equator.Loop.Time.Light
open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord.Algebra

variable {α : Type*} [DecidableEq α] {s t U : Finset α}
open MeasureTheory
open scoped Kronecker InnerProductSpace

def stitch (hd : Disjoint s t) (hu : s ∪ t = U) :
    Wave.Space (Pattern s) (Pattern t) ≃ₗᵢ[ℂ] LatticeSpace U :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (split hd hu).symm

theorem stitch_action (hd : Disjoint s t) (hu : s ∪ t = U) (hs : s ⊆ U)
    (X : Matrix (Pattern s) (Pattern s) ℂ) (V : Matrix (Pattern s) (Pattern t) ℂ) :
    Wave.onRegion hs X (stitch hd hu (Wave.embed V)) = stitch hd hu (Wave.embed (X * V)) := by
  have h : U \ s = t := by
    rw [← hu]
    ext a
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,Finset.disjoint_right.mp hd h⟩⟩
  subst t
  have he : (stitch hd hu).conjStarAlgEquiv (Wave.rows (Pattern (U \ s)) X) =
      Wave.onRegion hs X :=
    Wave.conjugate_reindex (split hd hu) (X ⊗ₖ (1 : Matrix
      (Pattern (U \ s)) (Pattern (U \ s)) ℂ))
  rw [← he,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply,Wave.rows_embed]

theorem stitch_full (μ : ProbabilityMeasure (α → Bool)) (hd : Disjoint s t) (hu : s ∪ t = U) :
    stitch hd hu (Wave.embed ((amplitude μ s t).map Complex.ofReal)) = Wave.full μ U := by
  ext p
  obtain ⟨⟨x,y⟩,rfl⟩ := (split hd hu).symm.surjective p
  change ((amplitude μ s t) ((split hd hu) ((split hd hu).symm (x,y))).1
    ((split hd hu) ((split hd hu).symm (x,y))).2 : ℂ) =
      (Real.sqrt (weight μ ((split hd hu).symm (x,y))) : ℂ)
  rw [Equiv.apply_symm_apply,weight,cylinder_split_symm]
  rfl

theorem expect_full (μ : ProbabilityMeasure (α → Bool)) (hs : s ⊆ U)
    (X : Matrix (Pattern s) (Pattern s) ℂ) :
    expect (Wave.full μ U) (Wave.onRegion hs X) =
      ((reduction μ s (U \ s)).map Complex.ofReal * X).trace := by
  have hd : Disjoint s (U \ s) := disjoint_sdiff_self_right
  have hu := Finset.union_sdiff_of_subset hs
  rw [expect_apply,← stitch_full μ hd hu,stitch_action hd hu hs,
    LinearIsometryEquiv.inner_map_map,Wave.inner_embed,Lift.pairing,
    ← Matrix.mul_assoc,Matrix.trace_mul_cycle]
  congr 2
  ext i j
  simp [reduction,Matrix.mul_apply]

def column (z : Pattern t) (v : LatticeSpace s) : Matrix (Pattern s) (Pattern t) ℂ :=
  Matrix.of fun p q => if q = z then v p else 0

theorem column_mul (z : Pattern t) (v : LatticeSpace s)
    (X : Matrix (Pattern s) (Pattern s) ℂ) :
    X * column z v = column z (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Pattern s) X v) := by
  ext i j
  by_cases hj : j = z <;>
    simp [column,Matrix.mul_apply,Matrix.mulVec,dotProduct,hj]

theorem column_inner (z : Pattern t) (v w : LatticeSpace s) :
    ⟪Wave.embed (column z v),Wave.embed (column z w)⟫_ℂ = ⟪v,w⟫_ℂ := by
  simp [Wave.embed,column,PiLp.inner_apply,RCLike.inner_apply,
    Fintype.sum_prod_type,ite_mul]

variable (μ : ProbabilityMeasure (α → Bool)) (ht : t ⊆ U) (z : Pattern t)

def branch : LatticeSpace U :=
  stitch disjoint_sdiff_self_left (Finset.sdiff_union_of_subset ht)
    (Wave.embed (column z (Wave.full (PinnedLaw μ z) (U \ t))))

theorem norm_branch : ‖branch μ ht z‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,one_pow,branch,LinearIsometryEquiv.norm_map]
  have h := column_inner z (Wave.full (PinnedLaw μ z) (U \ t)) (Wave.full (PinnedLaw μ z) (U \ t))
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,Wave.norm_full] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  simpa using h

theorem branch_expect (hs : s ⊆ U \ t) (X : Matrix (Pattern s) (Pattern s) ℂ) :
    expect (branch μ ht z) (Wave.onRegion (hs.trans Finset.sdiff_subset) X) =
      ((reduction (PinnedLaw μ z) s ((U \ t) \ s)).map Complex.ofReal * X).trace := by
  rw [← expect_full (PinnedLaw μ z) hs,expect_apply,expect_apply,branch,
    ← Edge.onRegion_trans hs (Finset.sdiff_subset : U \ t ⊆ U),stitch_action,
    LinearIsometryEquiv.inner_map_map,column_mul,StarAlgEquiv.apply_symm_apply,column_inner]

theorem project_full :
    recordProjection ht z (Wave.full μ U) = (Real.sqrt (weight μ z) : ℂ) • branch μ ht z := by
  let e : Pattern U ≃ Pattern (U \ t) × Pattern t :=
    split disjoint_sdiff_self_left (Finset.sdiff_union_of_subset ht)
  ext q
  rw [recordProjection.apply]
  change (if (e q).2 = z then (Real.sqrt (weight μ q) : ℂ) else 0) =
    (Real.sqrt (weight μ z) : ℂ) * (if (e q).2 = z then
      (Real.sqrt (weight (PinnedLaw μ z) (e q).1) : ℂ) else 0)
  obtain ⟨⟨x,y⟩,rfl⟩ := e.symm.surjective q
  rw [Equiv.apply_symm_apply]
  by_cases h : y = z
  · subst y
    simp only [ite_true,← Complex.ofReal_mul,← Real.sqrt_mul (weight_nonneg μ z)]
    have hw : weight μ z * weight (PinnedLaw μ z) x =
        μ.toMeasure.real (cylinder z ∩ cylinder x) :=
      weight_mul_pinned_apply μ z (cylinder x)
    dsimp only [e]
    rw [hw,weight,cylinder_split_symm,Set.inter_comm (cylinder x)]
  rw [ite_eq_right h,ite_eq_right h,mul_zero]

theorem norm_sq_project_full :
    ‖recordProjection ht z (Wave.full μ U)‖^2 = weight μ z := by
  rw [project_full,norm_smul,norm_branch,mul_one,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt (weight_nonneg μ z)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Region
end
