module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Reset
public import UniqueCFT.Entropy.PlaneRestriction

/-! The regrouped tail reset adjoins independent pure uniform
amplitudes on the two sides of the same pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail

open Matrix UniqueCFT.Entropy
open UniqueCFT.Entropy.Mutual
open scoped Kronecker

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [Nonempty C] [Nonempty D]

theorem attach_pair (M : Matrix (A × B) (A × B) ℝ) :
    let e := Equiv.prodProdProdComm A C B D
    ((attachUniform A C).tensor (attachUniform B D)).map M =
      Matrix.reindex e.symm e.symm ((attachUniform (A × B) (C × D)).map M) := by
  intro e
  let W := uniformEmbedding (A × B) (C × D)
  have hW : uniformEmbedding A C ⊗ₖ uniformEmbedding B D = W.submatrix e id := by
    ext ⟨⟨a,c⟩,⟨b,d⟩⟩ ⟨a',b'⟩
    change (if a = a' then Real.sqrt ((Fintype.card C : ℝ)⁻¹) else 0) *
        (if b = b' then Real.sqrt ((Fintype.card D : ℝ)⁻¹) else 0) =
      if (a,b) = (a',b') then Real.sqrt ((Fintype.card (C × D) : ℝ)⁻¹) else 0
    simp only [Prod.mk.injEq, Fintype.card_prod, Nat.cast_mul, mul_inv,
      Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
    split_ifs <;> simp_all
  change (∑ _ : Fin (Fintype.card (Fin 1 × Fin 1)),
    (uniformEmbedding A C ⊗ₖ uniformEmbedding B D) * M *
      (uniformEmbedding A C ⊗ₖ uniformEmbedding B D)ᵀ) = _
  have hn : Fintype.card (Fin 1 × Fin 1) = 1 := by simp
  rw [hn, Fin.sum_univ_one, hW]
  have hm : (attachUniform (A × B) (C × D)).map M = W * M * Wᵀ := by
    change (∑ _ : Fin 1, W * M * Wᵀ) = _
    rw [Fin.sum_univ_one]
  rw [hm]
  ext x y
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, reindex_apply, Equiv.symm_symm, id_eq]

private theorem attach_traceRight (M : Matrix (A × C) (A × C) ℝ) :
    (attachUniform A C).map (traceRight M) = (resetUniform A C).map M := by
  ext x y
  rw [attachUniform_entry, resetUniform_entry, traceRight_apply]

variable {ι : Type} [DecidableEq ι] {s t s₀ t₀ : Finset ι}

def attachPattern (h : s₀ ⊆ s) : Channel (UniqueCFT.Entropy.Pattern s₀) (UniqueCFT.Entropy.Pattern s) :=
  (ofEquiv (subsetSplit h).symm).comp (attachUniform (UniqueCFT.Entropy.Pattern s₀) (UniqueCFT.Entropy.Pattern (s \ s₀)))

theorem attach_pattern_pair (hs : s₀ ⊆ s) (ht : t₀ ⊆ t)
    (M : Matrix (UniqueCFT.Entropy.Pattern s₀ × UniqueCFT.Entropy.Pattern t₀) (UniqueCFT.Entropy.Pattern s₀ × UniqueCFT.Entropy.Pattern t₀) ℝ) :
    let e := regroup (subsetSplit hs) (subsetSplit ht)
    ((attachPattern hs).tensor (attachPattern ht)).map M =
      Matrix.reindex e.symm e.symm
        ((attachUniform (UniqueCFT.Entropy.Pattern s₀ × UniqueCFT.Entropy.Pattern t₀) (UniqueCFT.Entropy.Pattern (s \ s₀) × UniqueCFT.Entropy.Pattern (t \ t₀))).map M) := by
  intro e
  unfold attachPattern
  rw [map_tensor_comp, map_tensor_equiv, attach_pair]
  rfl

theorem attach_restricted (hs : s₀ ⊆ s) (ht : t₀ ⊆ t)
    (M : Matrix (UniqueCFT.Entropy.Pattern s × UniqueCFT.Entropy.Pattern t) (UniqueCFT.Entropy.Pattern s × UniqueCFT.Entropy.Pattern t) ℝ) :
    let e := regroup (subsetSplit hs) (subsetSplit ht)
    ((attachPattern hs).tensor (attachPattern ht)).map (restrictBoth (subsetSplit hs) (subsetSplit ht) M) =
      Matrix.reindex e.symm e.symm
        ((resetUniform (UniqueCFT.Entropy.Pattern s₀ × UniqueCFT.Entropy.Pattern t₀) (UniqueCFT.Entropy.Pattern (s \ s₀) × UniqueCFT.Entropy.Pattern (t \ t₀))).map
          (Matrix.reindex e e M)) := by
  intro e
  rw [attach_pattern_pair]
  exact congrArg (Matrix.reindex e.symm e.symm) (attach_traceRight (Matrix.reindex e e M))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail
end
