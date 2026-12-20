module

public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic

/-! Counting a pruned tree by edges between its boundary marks,
continuity/scalar-phase §4.2. Each nonempty collection of edges has a
bridge. Splitting at that bridge counts both resulting trees, including
singleton vertices. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

variable {V ι : Type*}

theorem branch_tree_card (B : Finset V) (J : Finset ι) (f g : ι → V)
    (hb : B.Nonempty) (hm : ∀ i ∈ J, f i ∈ B ∧ g i ∈ B)
    (hs : ∀ I ⊆ J, I.Nonempty → ∃ i ∈ I, ∃ A : Set V, f i ∈ A ∧ g i ∉ A ∧
      ∀ j ∈ I, j ≠ i → (f j ∈ A ↔ g j ∈ A)) :
    J.card < B.card := by
  classical
  suffices h : ∀ I ⊆ J, ∀ C : Finset V, C.Nonempty →
      (∀ i ∈ I, f i ∈ C ∧ g i ∈ C) → I.card < C.card from
    h J (Finset.Subset.refl _) B hb hm
  intro I
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    intro hI C hc hC
    rcases I.eq_empty_or_nonempty with rfl | hne
    · exact Finset.card_pos.mpr hc
    obtain ⟨i, hi, A, ha, hb', hsplit⟩ := hs I hI hne
    have step (P : V → Prop) [DecidablePred P] (hn : ∃ x ∈ C, P x)
        (he : ∀ j ∈ I, j ≠ i → (P (f j) ↔ P (g j))) :
        ((I.erase i).filter fun j => P (f j)).card < (C.filter P).card := by
      have hsub := Finset.ssubset_of_subset_of_ssubset
        (Finset.filter_subset (fun j => P (f j)) (I.erase i)) (Finset.erase_ssubset hi)
      refine ih _ hsub (hsub.1.trans hI) _ (Finset.filter_nonempty_iff.mpr hn) ?_
      intro j hj
      obtain ⟨hj, hp⟩ := Finset.mem_filter.mp hj
      obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
      exact ⟨Finset.mem_filter.mpr ⟨(hC j hj).1, hp⟩,
        Finset.mem_filter.mpr ⟨(hC j hj).2, (he j hj hji).mp hp⟩⟩
    have hl := step (· ∈ A) ⟨f i, (hC i hi).1, ha⟩ hsplit
    have hr := step (· ∉ A) ⟨g i, (hC i hi).2, hb'⟩
      (fun j hj hji => not_congr (hsplit j hj hji))
    have he := Finset.card_filter_add_card_filter_not (s := I.erase i) (fun j => f j ∈ A)
    have hv := Finset.card_filter_add_card_filter_not (s := C) (· ∈ A)
    have hi' := Finset.card_erase_add_one hi
    omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
