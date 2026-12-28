module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Vacuum
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic

/-! Exact removal of the vacuum component in a commutative algebra,
followed by a linear evaluation. This also applies to ordinary products
of bounded real observations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas

open Finset Real
open scoped Classical

variable {I A E : Type*} [CommRing A] [Algebra ℝ A] [AddCommMonoid E] [Module ℝ E]

/-- Expand each occupied object into scalar and centered parts. -/
theorem center (U : I → A) (a : I → ℝ) (φ : A →ₗ[ℝ] E) (t : Finset I) :
    φ (∏ i ∈ t, U i) =
      ∑ b ∈ t.powerset, (∏ i ∈ t \ b, a i) • φ (∏ i ∈ b, (U i - algebraMap ℝ A (a i))) := by
  let B (i : I) := U i - algebraMap ℝ A (a i)
  have he : (∏ i ∈ t, U i) = ∏ i ∈ t, (B i + algebraMap ℝ A (a i)) :=
    prod_congr rfl fun i _ => (sub_add_cancel _ _).symm
  rw [he,prod_add B (fun i => algebraMap ℝ A (a i)),map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← map_smul, Algebra.smul_def, map_prod, mul_comm]

variable {G : Gas I} {w a : I → ℝ} {s : Finset I}

theorem Small.evaluate (h : G.Small a w s) (U : I → A) (φ : A →ₗ[ℝ] E) :
    φ (G.partition U s) = exp (G.pressure a s) •
      ∑ b ∈ G.families s, ∑ q ∈ (G.marked s b).powerset,
        (∏ f ∈ q, G.adjustment a f) • φ (∏ i ∈ b, (U i - algebraMap ℝ A (a i))) := by
  rw [partition, map_sum]
  exact h.extract _ _ (fun t _ => center U a φ t)

/-- There is no contribution from a distinguished vacuum reading in
the centered one-object term. -/
theorem zero (φ : A →ₗ[ℝ] ℝ) (hφ : φ 1 = 1) (v : A) :
    φ (v - algebraMap ℝ A (φ v)) = 0 := by
  rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, hφ, smul_eq_mul,
    mul_one, sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas
