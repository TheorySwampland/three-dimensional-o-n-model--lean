module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Region
import Mathlib.Data.Matrix.Basis

/-! Products of two local actions give all matrix units on the union
of their disjoint supports. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Region

open Equator.Loop.Time.Light
open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord.Algebra

variable {α : Type*} [DecidableEq α] {s t U : Finset α}
open scoped Kronecker

theorem mul_region (hd : Disjoint s t) (hs : s ⊆ U) (ht : t ⊆ U)
    (X : Matrix (Pattern s) (Pattern s) ℂ) (Y : Matrix (Pattern t) (Pattern t) ℂ) :
    Wave.onRegion hs X * Wave.onRegion ht Y =
      Wave.onRegion (Finset.union_subset hs ht)
        ((X ⊗ₖ Y).submatrix (split hd rfl) (split hd rfl)) := by
  have hu := Finset.union_subset hs ht
  rw [← Wave.permute_west hd hu,← Wave.permute_east hd hu,← map_mul,
    Wave.west,Wave.east,Wave.rows,Wave.rows,← map_mul,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,
    Matrix.one_mul,Matrix.one_mul,Wave.permute,Wave.conjugate_reindex]
  rfl

theorem single_union (hd : Disjoint s t) (hs : s ⊆ U) (ht : t ⊆ U)
    (p q : Pattern (s ∪ t)) (z : ℂ) :
    Wave.onRegion (Finset.union_subset hs ht) (Matrix.single p q z) ∈
      join (Region hs) (Region ht) := by
  let e : Pattern (s ∪ t) ≃ Pattern s × Pattern t := split hd rfl
  have hm := mul_mem (le_join_left (Region hs) (Region ht)
    (basic hs (Matrix.single (e p).1 (e q).1 z))) (le_join_right _ _
      (basic ht (Matrix.single (e p).2 (e q).2 1)))
  rw [mul_region hd,Matrix.single_kronecker_single,mul_one] at hm
  have he : (Matrix.single (e p) (e q) z).submatrix e e = Matrix.single p q z := by
    ext a b
    simp only [Matrix.submatrix_apply,Matrix.single_apply,e.injective.eq_iff]
  rw [← he]
  exact hm

theorem disjoint_join (hd : Disjoint s t) (hs : s ⊆ U) (ht : t ⊆ U) :
    join (Region hs) (Region ht) = Region (Finset.union_subset hs ht) := by
  refine le_antisymm (join_le.mpr ⟨mono Finset.subset_union_left,mono Finset.subset_union_right⟩) ?_
  intro Y hY
  obtain ⟨X,rfl⟩ := (mem_iff _).mp hY
  rw [← Edge.regionHom_apply,Matrix.matrix_eq_sum_single X,map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_sum]
  refine sum_mem fun j _ => ?_
  rw [Edge.regionHom_apply]
  exact single_union hd hs ht i j _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Region
end
