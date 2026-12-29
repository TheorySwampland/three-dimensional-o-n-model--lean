module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Coordinate

/-! Enlargement and disjointness of regions in the finite plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave

open Matrix UniqueCFT.Entropy
open scoped Kronecker

variable {α : Type*} [DecidableEq α] {s t U : Finset α}

theorem enlarge (hst : s ⊆ t) (ht : t ⊆ U) (x : Matrix (Pattern s) (Pattern s) ℂ) :
    ∃ y : Matrix (Pattern t) (Pattern t) ℂ, onRegion (hst.trans ht) x = onRegion ht y := by
  let y := Matrix.of fun p q : Pattern t => x (restrictBits hst p) (restrictBits hst q) *
    (1 : Matrix (Pattern (t \ s)) (Pattern (t \ s)) ℂ) (rest s p) (rest s q)
  refine ⟨y, ?_⟩
  rw [onRegion, onRegion]
  congr 1
  ext p q
  have he : rest s p = rest s q ↔
      rest s (restrictBits ht p) = rest s (restrictBits ht q) ∧ rest t p = rest t q :=
    rest_iff disjoint_sdiff_self_right (Finset.sdiff_subset.trans ht)
      (Finset.union_sdiff_of_subset hst) p q
  have hh (w : Pattern U) : restrictBits hst (restrictBits ht w) = restrictBits (hst.trans ht) w :=
    rfl
  simp only [y, Matrix.of_apply, Matrix.one_apply, he, hh]
  split_ifs <;> simp_all

theorem disjoint_commute (hd : Disjoint s t) (hs : s ⊆ U) (ht : t ⊆ U)
    (x : Matrix (Pattern s) (Pattern s) ℂ) (y : Matrix (Pattern t) (Pattern t) ℂ) :
    Commute (onRegion hs x) (onRegion ht y) := by
  have hu := Finset.union_subset hs ht
  rw [← permute_west hd hu, ← permute_east hd hu]
  apply Commute.map
  unfold west east rows
  apply Commute.map
  simp only [Commute, SemiconjBy, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave
end
