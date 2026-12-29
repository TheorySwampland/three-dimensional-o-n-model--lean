module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Algebra
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.RingTheory.SimpleRing.Matrix

/-! The isometric digit algebra on the full face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row)
open Light.Plane (Whole)
open Light.Edge
open NonGaussian (betaChi)
open scoped Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

local notation "Op" => Whole ν →L[ℂ] Whole ν
private def represented (s : Finset Bit) : Matrix (Row s) (Row s) ℂ →⋆ₐ[ℂ] Op where
  toFun := digit hν s
  map_zero' := digit_zero hν s
  map_one' := digit_one hν s
  map_add' := digit_add hν
  map_mul' := digit_mul hν
  commutes' z := by rw [Algebra.algebraMap_eq_smul_one, digit_smul, digit_one,
    Algebra.algebraMap_eq_smul_one]
  map_star' := digit_star hν s

/-- No matrix norm is lost by representing a finite digit algebra on the whole plane. -/
theorem digit_isometric (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ) :
    ‖digit hν s M‖ = ‖M‖ := by
  let Ω : Whole ν := Planar.vacuum Recovery.Plane.face ν.toMeasure
  have hΩ : ‖Ω‖ = 1 := Planar.norm_vacuum _ _
  let : Nontrivial (Whole ν) :=
    ⟨Ω, 0, fun h => one_ne_zero (hΩ.symm.trans (norm_eq_zero.mpr h))⟩
  exact NonUnitalStarAlgHom.norm_map (represented hν s)
    (represented hν s).toAlgHom.toRingHom.injective M

private theorem common_support {A B : Op}
    (ha : ∃ s : Finset Bit, ∃ M : Matrix (Row s) (Row s) ℂ,
      digit hν s M = A)
    (hb : ∃ s : Finset Bit, ∃ M : Matrix (Row s) (Row s) ℂ,
      digit hν s M = B) :
    ∃ s : Finset Bit, ∃ M N : Matrix (Row s) (Row s) ℂ,
      digit hν s M = A ∧ digit hν s N = B := by
  obtain ⟨s, M, rfl⟩ := ha
  obtain ⟨t, N, rfl⟩ := hb
  have h : s ⊆ s ∪ t := Finset.subset_union_left
  have k : t ⊆ s ∪ t := Finset.subset_union_right
  exact ⟨s ∪ t, _, _,
    (digit_extend hν h M),
    (digit_extend hν k N)⟩

def digits : StarSubalgebra ℂ Op where
  carrier := {A | ∃ s : Finset Bit, ∃ M : Matrix (Row s) (Row s) ℂ,
    digit hν s M = A}
  add_mem' := by
    intro A B hA hB
    obtain ⟨s, M, N, rfl, rfl⟩ := common_support hν hA hB
    refine ⟨s, M+N, ?_⟩
    rw [digit_add]
  mul_mem' := by
    intro A B hA hB
    obtain ⟨s, M, N, rfl, rfl⟩ := common_support hν hA hB
    refine ⟨s, M*N, ?_⟩
    rw [digit_mul]
  algebraMap_mem' r := by
    refine ⟨∅, r • 1, ?_⟩
    rw [digit_smul, digit_one, Algebra.algebraMap_eq_smul_one]
  star_mem' := by
    rintro A ⟨s, M, rfl⟩
    exact ⟨s, star M, digit_star hν s M⟩

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
