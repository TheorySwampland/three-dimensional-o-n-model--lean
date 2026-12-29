module

public import UniqueCFT.Entropy.SubmodularInfo
import Mathlib.Tactic.Linarith

/-! Two end readings on one finite sample. The first identity holds
for any real set function. The bound discards just two nonnegative
conditional information readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Redundancy.Finite

open UniqueCFT.Entropy Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → ℝ}
    {L R D T A B P Q : Finset ι}

theorem identity (S : Finset ι → ℝ) (L R D T : Finset ι) :
    cmi S T D (L ∪ R) = cmi S T (D ∪ R) L + cmi S T (D ∪ L) R +
      cmi S L D R - cmi S L (D ∪ T) R := by
  rw [cmi_chain]
  have h := cmi_chain S L D R T
  rw [union_comm R T,cmi_chain,cmi_symm S L (D ∪ R) T,cmi_symm S L D T] at h
  linarith only [h]

theorem expansion (hs : Submodular S)
    (hsep : Disjoint (L ∪ (P ∪ A)) (R ∪ (Q ∪ B))) :
    cmi S (L ∪ P) (D ∪ T ∪ A ∪ B) (R ∪ Q) ≤
      cmi S L (D ∪ T) R + cmi S (P ∪ A) (L ∪ D ∪ T) R +
        cmi S (Q ∪ B) (R ∪ D ∪ T) (L ∪ (P ∪ A)) := by
  have h₁ : Disjoint A (B ∪ (R ∪ Q)) := by
    rw [show B ∪ (R ∪ Q) = R ∪ (Q ∪ B) by ac_rfl]
    exact hsep.mono_left (subset_union_right.trans subset_union_right)
  have h₂ : Disjoint (L ∪ P) B :=
    hsep.mono (union_subset_union (Subset.refl _) subset_union_left)
      (subset_union_right.trans subset_union_right)
  have h₃ := hs.cmi_le_chain (B := D ∪ T ∪ A) (D := R ∪ Q)
    (show (L ∪ P) ∩ B ⊆ D ∪ T ∪ A from fun _ h =>
        (disjoint_left.mp h₂ (mem_inter.mp h).1 (mem_inter.mp h).2).elim)
  have h₄ := hs.cmi_le_chain (B := D ∪ T) (D := L ∪ P)
    (show (B ∪ (R ∪ Q)) ∩ A ⊆ D ∪ T from fun _ h =>
      (disjoint_left.mp h₁ (mem_inter.mp h).2 (mem_inter.mp h).1).elim)
  rw [cmi_symm S (L ∪ P) _ (B ∪ (R ∪ Q))] at h₃
  apply (h₃.trans h₄).trans_eq
  rw [show A ∪ (L ∪ P) = L ∪ (P ∪ A) by ac_rfl,
    show B ∪ (R ∪ Q) = R ∪ (Q ∪ B) by ac_rfl,cmi_symm,cmi_chain,
    cmi_symm S _ _ R,cmi_chain,cmi_symm S R _ L,cmi_symm S R _ (P ∪ A),
    cmi_symm S (L ∪ (P ∪ A)) _ (Q ∪ B),
    show D ∪ T ∪ L = L ∪ D ∪ T by ac_rfl,
    show D ∪ T ∪ R = R ∪ D ∪ T by ac_rfl]

theorem bound (hs : Submodular S)
    (hsep : Disjoint (L ∪ (P ∪ A)) (R ∪ (Q ∪ B))) :
    cmi S T D (L ∪ R) ≤ cmi S T (D ∪ R) L + cmi S T (D ∪ L) R +
      cmi S L D R - cmi S (L ∪ P) (D ∪ T ∪ A ∪ B) (R ∪ Q) +
      cmi S (P ∪ A) (L ∪ D ∪ T) R +
      cmi S (Q ∪ B) (R ∪ D ∪ T) (L ∪ (P ∪ A)) := by
  rw [identity]
  linarith only [expansion (D := D) (T := T) hs hsep]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Redundancy.Finite
