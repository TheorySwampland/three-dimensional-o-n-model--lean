module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Support

/-! # The flip acts only on regions that contain the selected bit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Matrix UniqueCFT.Entropy

variable {α : Type*} [DecidableEq α] {s t u : Finset α} {i : α}

def flipMatrix (hi : i ∈ u) : Matrix (Pattern u) (Pattern u) ℂ :=
  Matrix.of fun p q => if flip hi p = q then 1 else 0

theorem swap_eq_matrix (hi : i ∈ u) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Pattern u) (flipMatrix hi) = swap hi := by
  ext x p
  rw [swap_apply]
  change _ = x (flip hi p)
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, flipMatrix, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem restrict_flip (hs : s ⊆ u) (hi : i ∈ s) (p : Pattern u) :
    Wave.restrictBits hs (flip (hs hi) p) = flip hi (Wave.restrictBits hs p) := by
  funext j
  simp only [Wave.restrictBits, flip_apply, Subtype.ext_iff]

theorem restrict_flip_of_notMem (ht : t ⊆ u) (hi : i ∈ u) (hit : i ∉ t) (p : Pattern u) :
    Wave.restrictBits ht (flip hi p) = Wave.restrictBits ht p := by
  funext j
  have hj : (j : α) ≠ i := fun h => hit (h ▸ j.prop)
  simp only [Wave.restrictBits, flip_apply, Subtype.ext_iff, ite_eq_right hj]

theorem swap_eq_onRegion (hs : s ⊆ u) (hi : i ∈ s) :
    swap (hs hi) = Wave.onRegion hs (flipMatrix hi) := by
  rw [← swap_eq_matrix (hs hi), Wave.onRegion]
  apply congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Pattern u))
  ext p q
  let e : Pattern u ≃ Pattern s × Pattern (u \ s) :=
    split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hs)
  have hrest : Wave.rest s (flip (hs hi) p) = Wave.rest s p :=
    restrict_flip_of_notMem Finset.sdiff_subset (hs hi) (fun h => (Finset.mem_sdiff.mp h).2 hi) p
  have he : flip (hs hi) p = q ↔
      flip hi (Wave.restrictBits hs p) = Wave.restrictBits hs q ∧ Wave.rest s p = Wave.rest s q := by
    rw [← restrict_flip hs hi, ← hrest]
    change flip (hs hi) p = q ↔ (e (flip (hs hi) p)).1 = (e q).1 ∧
      (e (flip (hs hi) p)).2 = (e q).2
    rw [← Prod.ext_iff, e.apply_eq_iff_eq]
  simp only [flipMatrix, Matrix.of_apply, Matrix.one_apply, he]
  split_ifs <;> simp_all

theorem swap_commute (hi : i ∈ u) (ht : t ⊆ u) (hit : i ∉ t)
    (Y : Matrix (Pattern t) (Pattern t) ℂ) : Commute (swap hi) (Wave.onRegion ht Y) := by
  let hs : ({i} : Finset α) ⊆ u := Finset.singleton_subset_iff.mpr hi
  have h := swap_eq_onRegion hs (Finset.mem_singleton_self i)
  rw [show swap hi = Wave.onRegion hs (flipMatrix (Finset.mem_singleton_self i)) from h]
  exact Wave.disjoint_commute (Finset.disjoint_singleton_left.mpr hit) hs ht _ Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
