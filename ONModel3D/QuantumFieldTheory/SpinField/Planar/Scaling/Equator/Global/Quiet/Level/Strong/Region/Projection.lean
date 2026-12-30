module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Region
import Mathlib.Data.Matrix.Basis

/-! Coordinate projections for a spin record and the corresponding
resolution of the identity on the full layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Equator.Loop.Time.Light
open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord.Algebra

variable {α : Type*} [DecidableEq α] {s t U : Finset α}

def recordProjection (hs : s ⊆ U) (z : Pattern s) :
    LatticeSpace U →L[ℂ] LatticeSpace U :=
  Wave.onRegion hs (Matrix.single z z 1)

namespace recordProjection

variable (hs : s ⊆ U) (z : Pattern s)

theorem mem : recordProjection hs z ∈ Region hs := Region.basic hs _

theorem self : star (recordProjection hs z) = recordProjection hs z := by
  rw [recordProjection,← Edge.regionHom_apply,← map_star,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_single,star_one]

theorem idem : recordProjection hs z * recordProjection hs z = recordProjection hs z := by
  rw [recordProjection,← Edge.regionHom_apply,← map_mul,Matrix.single_mul_single_same,one_mul]

theorem total : (∑ z : Pattern s, star (recordProjection hs z) * recordProjection hs z) = 1 := by
  simp only [self,idem]
  simp only [recordProjection,← Edge.regionHom_apply,← map_sum,Matrix.sum_single_one,map_one]

theorem apply (v : LatticeSpace U) (q : Pattern U) :
    recordProjection hs z v q = if Wave.restrictBits hs q = z then v q else 0 := by
  simp only [recordProjection,Wave.onRegion,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,
    dotProduct,Matrix.of_apply]
  rw [Finset.sum_eq_single q]
  · by_cases h : Wave.restrictBits hs q = z
    · rw [h,ite_eq_left rfl,Matrix.one_apply_eq,Matrix.single_apply_same,one_mul,one_mul]
    rw [ite_eq_right h,Matrix.single_apply_of_row_ne (Ne.symm h),zero_mul,zero_mul]
  · intro p _ hp
    by_cases hr : Wave.rest s q = Wave.rest s p
    · have hd : ¬ (z = Wave.restrictBits hs q ∧ z = Wave.restrictBits hs p) := by
        rintro ⟨hq,hp'⟩
        apply hp
        exact (split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hs)).injective
          (Prod.ext (hp'.symm.trans hq) hr.symm)
      rw [Matrix.single_apply_of_ne _ _ _ _ _ hd,zero_mul,zero_mul]
    rw [Matrix.one_apply_ne hr,mul_zero,zero_mul]
  · simp

end recordProjection
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
