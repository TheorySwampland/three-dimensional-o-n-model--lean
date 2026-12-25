module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable.Affine
import Mathlib.Tactic.LinearCombination

/-! The extreme coefficients of the two parts of a homogeneous multiaffine function,
reconnect/exchange.md. The variables of a set `A` have one common value and the
others are weighted by `ξ`; the leading coefficients exchange one element. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable

open Finset

variable {L : Type} [DecidableEq L] {f : Finset L → ℝ} {a b : L} {A S : Finset L} {k : ℕ}
  {ξ : L → ℝ}

/-- The value `p` on the first set and `q ξ` on its complement. -/
def point (A : Finset L) (ξ : L → ℝ) (p q : ℝ) (l : L) : ℝ := if l ∈ A then p else q * ξ l

theorem prod_point (S : Finset L) (p q : ℝ) :
    ∏ l ∈ S, point A ξ p q l =
      p ^ (S ∩ A).card * (q ^ (S \ A).card * ∏ l ∈ S \ A, ξ l) := by
  rw [← prod_inter_mul_prod_sdiff S A]
  congr 1
  · exact prod_eq_pow_card fun l hl => ite_eq_left (mem_inter.mp hl).2
  · rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun l hl => ite_eq_right (mem_sdiff.mp hl).2

theorem card_split (S A : Finset L) : (S ∩ A).card + (S \ A).card = S.card :=
  card_inter_add_card_sdiff S A

theorem card_insert_part (hd : ∀ S, f S ≠ 0 → S.card = k) (hS : a ∉ S) (h : f (S ∪ {a}) ≠ 0) :
    S.card + 1 = k := by
  rw [← hd _ h, union_comm, ← insert_eq, card_insert_of_notMem hS]

theorem inter_lt (hA : A.card = k) (ha : a ∈ A) (hS : a ∉ S) : (S ∩ A).card + 1 ≤ k := by
  rw [← hA]
  exact card_lt_card ⟨inter_subset_right, fun h => hS (mem_inter.mp (h ha)).1⟩

theorem zero_term {n : ℕ} (hn : n ≠ 0) (c d : ℝ) : c * ((0 : ℝ) ^ n * d) = 0 := by
  rw [zero_pow hn, zero_mul, mul_zero]

variable [Fintype L]

theorem mem_rest : S ∈ (univ.erase a : Finset L).powerset ↔ a ∉ S :=
  mem_powerset.trans ⟨fun h hS => notMem_erase a _ (h hS), fun h _ hl =>
    mem_erase.mpr ⟨fun he => h (he ▸ hl), mem_univ _⟩⟩

theorem corner_full (hd : ∀ S, f S ≠ 0 → S.card = k) (hA : A.card = k) (ha : a ∈ A) :
    (∑ S ∈ (univ.erase a).powerset,
      f (S ∪ {a}) * ((0 : ℝ) ^ (S \ A).card * ∏ l ∈ S \ A, ξ l)) = f A := by
  rw [sum_eq_single (A.erase a)]
  · rw [sdiff_eq_empty_iff_subset.mpr (erase_subset a A), union_comm, ← insert_eq,
      insert_erase ha]
    simp
  · intro S hS hne
    have hS := mem_rest.mp hS
    by_cases h : f (S ∪ {a}) = 0
    · rw [h, zero_mul]
    refine zero_term (fun h' => hne ?_) _ _
    have := card_insert_part hd hS h
    refine eq_of_subset_of_card_le (fun l hl => mem_erase.mpr ⟨fun h => hS (h ▸ hl),
      sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h') hl⟩) ?_
    rw [card_erase_of_mem ha]
    omega
  · exact fun h => absurd (mem_rest.mpr (notMem_erase a A)) h

theorem corner_empty (hd : ∀ S, f S ≠ 0 → S.card = k) (hB : Aᶜ.card = k) (ha : a ∈ A) :
    (∑ S ∈ (univ.erase a).powerset,
      f (S ∪ ∅) * ((0 : ℝ) ^ (S ∩ A).card * ∏ l ∈ S \ A, ξ l)) = f Aᶜ * ∏ l ∈ Aᶜ, ξ l := by
  rw [sum_eq_single Aᶜ]
  · rw [disjoint_iff_inter_eq_empty.mp (disjoint_compl_left (a := A)),
      sdiff_eq_self_of_disjoint (disjoint_compl_left (a := A))]
    simp
  · intro S _ hne
    by_cases h : f (S ∪ ∅) = 0
    · rw [h, zero_mul]
    refine zero_term (fun h' => hne ?_) _ _
    have := hd _ h
    rw [union_empty] at this
    exact eq_of_subset_of_card_le (subset_compl_iff_disjoint_right.mpr
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h'))) (by omega)
  · exact fun h => absurd (mem_rest.mpr fun h => mem_compl.mp h ha) h

theorem corner_remove (hd : ∀ S, f S ≠ 0 → S.card = k) (hB : Aᶜ.card = k) (ha : a ∈ A) :
    (∑ S ∈ (univ.erase a).powerset,
      f (S ∪ {a}) * ((0 : ℝ) ^ (S ∩ A).card * ∏ l ∈ S \ A, ξ l)) =
      ∑ b ∈ Aᶜ, f (insert a (Aᶜ.erase b)) * ∏ l ∈ Aᶜ.erase b, ξ l := by
  have hj (b : L) : Disjoint (Aᶜ.erase b) A := disjoint_compl_left.mono_left (erase_subset b _)
  rw [← sum_subset (s₁ := Aᶜ.image fun b => Aᶜ.erase b), sum_image]
  · refine sum_congr rfl fun b _ => ?_
    rw [disjoint_iff_inter_eq_empty.mp (hj b), sdiff_eq_self_of_disjoint (hj b), union_comm,
      ← insert_eq]
    simp
  · intro b hb c _ h
    by_contra hne
    have h' : b ∈ Aᶜ.erase c := mem_erase.mpr ⟨hne, hb⟩
    exact notMem_erase b Aᶜ ((show Aᶜ.erase b = Aᶜ.erase c from h) ▸ h')
  · intro S hS
    obtain ⟨b, _, rfl⟩ := mem_image.mp hS
    exact mem_rest.mpr fun h => mem_compl.mp (mem_of_mem_erase h) ha
  · intro S hS hne
    have hS := mem_rest.mp hS
    by_cases h : f (S ∪ {a}) = 0
    · rw [h, zero_mul]
    refine zero_term (fun h' => hne ?_) _ _
    have hcard := card_insert_part hd hS h
    have hsub : S ⊆ Aᶜ := subset_compl_iff_disjoint_right.mpr
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h'))
    obtain ⟨b, hb⟩ := card_eq_one.mp
      (show (Aᶜ \ S).card = 1 by rw [card_sdiff_of_subset hsub]; omega)
    refine mem_image.mpr ⟨b, (mem_sdiff.mp (hb ▸ mem_singleton_self b)).1, ?_⟩
    rw [← sdiff_singleton_eq_erase, ← hb, Finset.sdiff_sdiff_eq_self hsub]

theorem corner_insert (hd : ∀ S, f S ≠ 0 → S.card = k) (hA : A.card = k) (ha : a ∈ A) :
    (∑ S ∈ (univ.erase a).powerset,
      f (S ∪ ∅) * ((0 : ℝ) ^ ((S \ A).card - 1) * ∏ l ∈ S \ A, ξ l)) =
      ∑ b ∈ Aᶜ, f (insert b (A.erase a)) * ξ b := by
  have hs {b : L} (hb : b ∈ Aᶜ) : insert b (A.erase a) \ A = {b} := by
    rw [insert_sdiff_of_notMem _ (mem_compl.mp hb),
      sdiff_eq_empty_iff_subset.mpr (erase_subset a A)]
    rfl
  rw [← sum_subset (s₁ := Aᶜ.image fun b => insert b (A.erase a)), sum_image]
  · refine sum_congr rfl fun b hb => ?_
    rw [hs hb, union_empty]
    simp
  · intro b hb c hc h
    have h' := congrArg (· \ A) (show insert b (A.erase a) = insert c (A.erase a) from h)
    simp only [hs hb, hs hc] at h'
    exact singleton_injective h'
  · intro S hS
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hS
    refine mem_rest.mpr fun h => ?_
    rcases mem_insert.mp h with rfl | h
    · exact mem_compl.mp hb ha
    · exact notMem_erase _ _ h
  · intro S hS hne
    have hS := mem_rest.mp hS
    by_cases h : f (S ∪ ∅) = 0
    · rw [h, zero_mul]
    refine zero_term (fun h' => hne ?_) _ _
    have hcard := hd _ h
    rw [union_empty] at hcard
    have h1 := card_split S A
    have h2 := inter_lt hA ha hS
    obtain ⟨b, hb⟩ := card_eq_one.mp (show (S \ A).card = 1 by omega)
    have hsub : S ∩ A = A.erase a := by
      refine eq_of_subset_of_card_le (fun l hl => mem_erase.mpr
        ⟨fun h => hS (h ▸ (mem_inter.mp hl).1), (mem_inter.mp hl).2⟩) ?_
      rw [card_erase_of_mem ha]
      omega
    refine mem_image.mpr ⟨b, mem_compl.mpr (mem_sdiff.mp (hb ▸ mem_singleton_self b)).2, ?_⟩
    rw [← hsub, insert_eq, ← hb, sdiff_union_inter]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable
end
