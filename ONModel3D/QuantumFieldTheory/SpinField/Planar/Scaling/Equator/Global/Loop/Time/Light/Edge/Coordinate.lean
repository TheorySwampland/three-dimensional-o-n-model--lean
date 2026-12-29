module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Mean

/-! # Coordinates with the flipped bit as a Boolean factor -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Matrix UniqueCFT.Entropy
open scoped Kronecker

variable {α : Type*} [DecidableEq α] {u : Finset α} {i : α}

private def boolPattern (i : α) : Pattern ({i} : Finset α) ≃ Bool where
  toFun p := p ⟨i, Finset.mem_singleton_self i⟩
  invFun b _ := b
  left_inv p := funext fun j => congrArg p (Subtype.ext (Finset.mem_singleton.mp j.prop).symm)
  right_inv _ := rfl

private def bitSplit (hi : i ∈ u) : Pattern u ≃ Pattern (u.erase i) × Bool :=
  (split (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase i u))
    (show u.erase i ∪ {i} = u by rw [Finset.union_singleton, Finset.insert_erase hi])).trans
    ((Equiv.refl _).prodCongr (boolPattern i))

private theorem bitSplit_first (hi : i ∈ u) (p : Pattern u) :
    (bitSplit hi p).1 = Wave.restrictBits (Finset.erase_subset i u) p := rfl

private theorem bitSplit_second (hi : i ∈ u) (p : Pattern u) :
    (bitSplit hi p).2 = p ⟨i, hi⟩ := rfl

private theorem bitSplit_flip (hi : i ∈ u) (p : Pattern u) :
    bitSplit hi (flip hi p) = ((bitSplit hi p).1, !(bitSplit hi p).2) := by
  apply Prod.ext
  · exact restrict_flip_of_notMem (Finset.erase_subset i u) hi (Finset.notMem_erase i u) p
  · simp [bitSplit_second, flip_apply]

private theorem rest_erase_eq (hi : i ∈ u) (p q : Pattern u) :
    Wave.rest (u.erase i) p = Wave.rest (u.erase i) q ↔ p ⟨i, hi⟩ = q ⟨i, hi⟩ := by
  constructor
  · intro h
    exact congrFun h ⟨i, Finset.mem_sdiff.mpr ⟨hi, Finset.notMem_erase i u⟩⟩
  · intro h
    funext j
    obtain ⟨hju, hjn⟩ := Finset.mem_sdiff.mp j.prop
    have hj : (j : α) = i := by
      by_contra hj
      exact hjn (Finset.mem_erase.mpr ⟨hj, hju⟩)
    have h' : (⟨j.val, hju⟩ : u) = ⟨i, hi⟩ := Subtype.ext hj
    change p ⟨j.val, hju⟩ = q ⟨j.val, hju⟩
    rwa [h']

/-- Reindex an ambient operator by its retained pattern and the selected bit. -/
def bitCoordinates (hi : i ∈ u) :
    (EuclideanSpace ℂ (Pattern u) →L[ℂ] EuclideanSpace ℂ (Pattern u))
      ≃⋆ₐ[ℂ] Matrix (Pattern (u.erase i) × Bool) (Pattern (u.erase i) × Bool) ℂ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitSplit hi)).conjStarAlgEquiv.trans
    (Matrix.toEuclideanCLM (n := Pattern (u.erase i) × Bool) (𝕜 := ℂ)).symm

private theorem bitCoordinates_matrix (hi : i ∈ u) (M : Matrix (Pattern u) (Pattern u) ℂ) :
    bitCoordinates hi (Matrix.toEuclideanCLM (n := Pattern u) (𝕜 := ℂ) M) =
      M.submatrix (bitSplit hi).symm (bitSplit hi).symm := by
  have h := Wave.conjugate_reindex (bitSplit hi).symm M
  simp only [Equiv.symm_symm] at h
  unfold bitCoordinates
  rw [StarAlgEquiv.trans_apply, h, StarAlgEquiv.symm_apply_apply]

theorem bitCoordinates_average (hi : i ∈ u) :
    bitCoordinates hi (average hi) = (1 : Matrix (Pattern (u.erase i)) (Pattern (u.erase i)) ℂ) ⊗ₖ
      meanMatrix := by
  have he : Matrix.toEuclideanCLM (n := Pattern u) (𝕜 := ℂ)
      ((1/2 : ℂ) • ((1 : Matrix (Pattern u) (Pattern u) ℂ) + flipMatrix hi)) =
      average hi := by
    rw [map_smul, map_add, map_one, swap_eq_matrix, average]
  rw [← he, bitCoordinates_matrix]
  ext ⟨p, b⟩ ⟨q, d⟩
  have hsame : (bitSplit hi).symm (p, b) = (bitSplit hi).symm (q, d) ↔ p = q ∧ b = d := by
    rw [(bitSplit hi).symm.apply_eq_iff_eq, Prod.mk.injEq]
  have hflip : flip hi ((bitSplit hi).symm (p, b)) = (bitSplit hi).symm (q, d) ↔
      p = q ∧ (!b) = d := by
    rw [← (bitSplit hi).apply_eq_iff_eq, bitSplit_flip, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Prod.mk.injEq]
  simp only [submatrix_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.one_apply,
    flipMatrix, Matrix.of_apply, hsame, hflip, Matrix.kronecker_apply, meanMatrix]
  by_cases h : p = q
  · cases b <;> cases d <;> simp [h]
  · simp [h]

theorem bitCoordinates_onRegion (hi : i ∈ u)
    (N : Matrix (Pattern (u.erase i)) (Pattern (u.erase i)) ℂ) :
    bitCoordinates hi (Wave.onRegion (Finset.erase_subset i u) N) =
      N ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
  rw [Wave.onRegion, bitCoordinates_matrix]
  ext ⟨p, b⟩ ⟨q, d⟩
  simp only [submatrix_apply, Matrix.of_apply, Matrix.kronecker_apply, Matrix.one_apply,
    rest_erase_eq hi, ← bitSplit_first hi, ← bitSplit_second hi, Equiv.apply_symm_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
