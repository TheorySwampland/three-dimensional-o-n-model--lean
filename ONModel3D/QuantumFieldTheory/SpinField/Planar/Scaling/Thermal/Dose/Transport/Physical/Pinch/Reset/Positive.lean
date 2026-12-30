module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Assembly.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Region
public import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Ring

/-! The square of a local matrix following the reset has nonnegative entries. Each
block of the reset has rank one, and the matrix preserves the exterior labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch

open Finset MeasureTheory UniqueCFT.Entropy
open Equator.Loop.Time.Light.Wave
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Hole.Assembly (single single_normal)
open Planar.Recovery.Plane.Hole.Project (T)

variable {α : Type} [DecidableEq α] {D Y Z : Finset α}

open Equator.Loop.Time.Light.Edge (regionHom regionHom_apply onRegion_trans)
open Hole.Project (control fiberMatrix)
open scoped ComplexOrder

private theorem block_nonneg {I K : Type} [Fintype I] [DecidableEq K]
    (key : I → K) (u : I → ℝ) (hu : ∀ i, 0 ≤ u i)
    (M : Matrix I I ℂ) (hm : ∀ i j, key i ≠ key j → M i j = 0) (i j : I) :
    0 ≤ (star (M * fiberMatrix key u) * (M * fiberMatrix key u)) i j := by
  let z (a : I) := ∑ b, M a b * (u b : ℂ)
  have hz (a b : I) : (M * fiberMatrix key u) a b =
      if key a = key b then z a * (u b : ℂ) else 0 := by
    rw [Matrix.mul_apply]
    by_cases h : key a = key b
    · rw [ite_eq_left h]
      unfold z
      rw [sum_mul]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : key a = key k
      · rw [fiberMatrix, ite_eq_left (hk.symm.trans h), Complex.ofReal_mul, mul_assoc]
      · rw [hm _ _ hk, zero_mul, zero_mul, zero_mul]
    · rw [ite_eq_right h]
      refine sum_eq_zero fun k _ => ?_
      by_cases hk : key a = key k
      · rw [fiberMatrix, ite_eq_right (fun e => h (hk.trans e)), mul_zero]
      · rw [hm _ _ hk, zero_mul]
  rw [Matrix.mul_apply]
  refine sum_nonneg fun a _ => ?_
  change 0 ≤ star ((M * fiberMatrix key u) a i) * (M * fiberMatrix key u) a j
  rw [hz, hz]
  split_ifs
  · rw [star_mul, show star (u i : ℂ) = (u i : ℂ) by simp,
      ← mul_assoc, mul_assoc _ (star (z a))]
    exact mul_nonneg (mul_nonneg (Complex.zero_le_real.mpr (hu i))
      (star_mul_self_nonneg _)) (Complex.zero_le_real.mpr (hu j))
  all_goals simp

theorem reset_positive (μ : ProbabilityMeasure (α → Bool)) (hy : Y ⊆ D) (hz : Z ⊆ D)
    (hd : Disjoint Y Z) :
    ∃ B : Matrix (Pattern (Y ∪ Z)) (Pattern (Y ∪ Z)) ℂ,
      T D Y (single μ hy hz) = onRegion (union_subset hy hz) B ∧ ∀ i j, 0 ≤ B i j := by
  refine ⟨_, Hole.Assembly.single_local μ hy hz hd, fun i j => ?_⟩
  unfold Hole.Project.control fiberMatrix
  split
  · exact Complex.zero_le_real.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · exact le_rfl

theorem sandwiched_positive (μ : ProbabilityMeasure (α → Bool)) (hy : Y ⊆ D) (hz : Z ⊆ D)
    (hd : Disjoint Y Z) (X : Matrix (Pattern Y) (Pattern Y) ℂ) :
    let A := onRegion hy X * T D Y (single μ hy hz)
    ∃ B : Matrix (Pattern (Y ∪ Z)) (Pattern (Y ∪ Z)) ℂ,
      star A * A = onRegion (union_subset hy hz) B ∧ ∀ i j, 0 ≤ B i j := by
  intro A
  let M := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Pattern (Y ∪ Z))).symm
    (onRegion (subset_union_left : Y ⊆ Y ∪ Z) X)
  let u := single μ (subset_union_left : Y ⊆ Y ∪ Z) subset_union_right
  let P := control Y Z u
  have hM : onRegion (union_subset hy hz) M = onRegion hy X :=
    onRegion_trans subset_union_left (union_subset hy hz) X
  have ha : A = regionHom (union_subset hy hz) (M * P) := by
    rw [map_mul,regionHom_apply,regionHom_apply,hM]
    exact congrArg (onRegion hy X * ·) (Hole.Assembly.single_local μ hy hz hd)
  refine ⟨star (M * P) * (M * P), ?_, ?_⟩
  · rw [ha,← regionHom_apply,← map_star,← map_mul]
  · refine block_nonneg (restrictBits subset_union_right) u (fun _ => Real.sqrt_nonneg _) M ?_
    intro i j h
    have he : rest Y i ≠ rest Y j := fun e => h (Hole.Assembly.restrict_eq subset_union_right hd e)
    unfold M
    rw [onRegion, StarAlgEquiv.symm_apply_apply, Matrix.of_apply,
      Matrix.one_apply, ite_eq_right he, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch
end
