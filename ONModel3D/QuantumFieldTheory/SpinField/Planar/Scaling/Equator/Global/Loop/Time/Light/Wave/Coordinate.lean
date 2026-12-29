module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region

/-! The spectator coordinates used for a product test do not affect the
full-plane action of either local matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave

open Matrix UniqueCFT.Entropy

variable {α : Type*} [DecidableEq α] {s t U : Finset α}

private theorem eq_row {u : Finset α} (hd : Disjoint s t) (ht : t ⊆ U) (hu : s ∪ t = u)
    (p q : Pattern U) (z : ℂ) :
    z * (1 : Matrix (Pattern t) (Pattern t) ℂ) (restrictBits ht p) (restrictBits ht q) *
        (1 : Matrix (Pattern (U \ u)) (Pattern (U \ u)) ℂ) (rest u p) (rest u q) =
      z * (1 : Matrix (Pattern (U \ s)) (Pattern (U \ s)) ℂ) (rest s p) (rest s q) := by
  simp only [Matrix.one_apply, rest_iff hd ht hu p q]
  split_ifs <;> simp_all

theorem permute_west (hd : Disjoint s t) (hu : s ∪ t ⊆ U) (hs : s ⊆ U)
    (x : Matrix (Pattern s) (Pattern s) ℂ) :
    (permute hd hu).conjStarAlgEquiv (west (Pattern t) (Pattern (U \ (s ∪ t))) x) =
      onRegion hs x := by
  rw [permute, west, rows, conjugate_reindex, onRegion]
  congr 1
  ext p q
  exact eq_row hd (Finset.subset_union_right.trans hu) rfl p q
    (x (restrictBits hs p) (restrictBits hs q))

theorem permute_east (hd : Disjoint s t) (hu : s ∪ t ⊆ U) (ht : t ⊆ U)
    (y : Matrix (Pattern t) (Pattern t) ℂ) :
    (permute hd hu).conjStarAlgEquiv (east (Pattern s) (Pattern (U \ (s ∪ t))) y) =
      onRegion ht y := by
  rw [permute, east, rows, conjugate_reindex, onRegion]
  congr 1
  ext p q
  have h := eq_row hd.symm (Finset.subset_union_left.trans hu) (Finset.union_comm t s)
    p q (y (restrictBits ht p) (restrictBits ht q))
  rw [mul_comm (y _ _)] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave
end
