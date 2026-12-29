module

public import UniqueCFT.Entropy.SubmodularInfo
import Mathlib.Tactic.Linarith

/-! # Reading a finite set block by block

The conditional information of a set is the sum of the costs of its
blocks, each one conditioned on the blocks already read. Only the
algebra of the four entropies is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square

open UniqueCFT.Entropy Finset

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

theorem cmi_union_left (H : Finset ι → ℝ) (A D J F : Finset ι) :
    cmi H (A ∪ D) J F = cmi H A J F + cmi H D (J ∪ A) F := by
  rw [cmi_symm, cmi_chain, cmi_symm H F, cmi_symm H F]

@[simp] theorem cmi_empty_left (H : Finset ι → ℝ) (J F : Finset ι) : cmi H ∅ J F = 0 := by
  simp [cmi]

theorem blocks (H : Finset ι → ℝ) (J P F : Finset ι) (K : Finset κ) (c : ι → κ) {b : ℝ}
    (hb : 0 ≤ b) (hd : Disjoint P J) (hc : ∀ i ∈ P, c i ∈ K)
    (cost : ∀ q ∈ K, ∀ I, J ⊆ I → I ⊆ J ∪ P → Disjoint {i ∈ P | c i = q} I →
      ({i ∈ P | c i = q}).Nonempty → cmi H {i ∈ P | c i = q} I F ≤ b) :
    cmi H P J F ≤ K.card * b := by
  suffices h : ∀ L ⊆ K, cmi H {i ∈ P | c i ∈ L} J F ≤ L.card * b by
    have hp : {i ∈ P | c i ∈ K} = P := filter_true_of_mem hc
    simpa only [hp] using h K (Subset.refl K)
  intro L
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    intro hL
    have hs := ih ((subset_insert _ _).trans hL)
    have he : {i ∈ P | c i ∈ insert q L} = {i ∈ P | c i ∈ L} ∪ {i ∈ P | c i = q} := by
      ext i
      simp only [mem_filter, mem_insert, mem_union]
      tauto
    rw [he, cmi_union_left, card_insert_of_notMem hq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine add_le_add hs ?_
    rcases ({i ∈ P | c i = q}).eq_empty_or_nonempty with h0 | h0
    · rw [h0, cmi_empty_left]
      exact hb
    refine cost q (hL (mem_insert_self _ _)) _ subset_union_left
      (union_subset_union_right (filter_subset _ _)) ?_ h0
    rw [disjoint_union_right]
    refine ⟨hd.mono_left (filter_subset _ _), disjoint_left.mpr fun i hi hj => ?_⟩
    rw [mem_filter] at hi hj
    exact hq (hi.2 ▸ hj.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square
end
