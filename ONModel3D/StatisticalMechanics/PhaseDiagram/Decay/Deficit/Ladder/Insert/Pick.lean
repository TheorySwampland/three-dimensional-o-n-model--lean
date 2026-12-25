module

public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Equiv.Prod

/-! The ranks of the labels of a table by decreasing height, and the choices of the new
slots of a table. See positive/insert.md, the section on symmetrization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Finset

/-- The label `a` comes before the label `i`. -/
def Before {n : ℕ} (η : Fin n → ℕ) (a i : Fin n) : Prop := η i < η a ∨ (η a = η i ∧ a < i)

instance {n : ℕ} (η : Fin n → ℕ) (a i : Fin n) : Decidable (Before η a i) := by
  unfold Before; infer_instance

/-- The number of the labels before a label. -/
def rank {n : ℕ} (η : Fin n → ℕ) (i : Fin n) : ℕ := #{a | Before η a i}

variable {n : ℕ} {η : Fin n → ℕ}

theorem rank_strict {i j : Fin n} (h : Before η i j) : rank η i < rank η j := by
  refine card_lt_card (ssubset_iff_of_subset (fun a ha => ?_) |>.mpr
    ⟨i, mem_filter.mpr ⟨mem_univ i, h⟩, fun hi => ?_⟩)
  · have h1 := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ a, ?_⟩
    unfold Before at h h1 ⊢
    rcases h with h | ⟨h,h'⟩ <;> rcases h1 with h1 | ⟨h1,h1'⟩
    · exact .inl (h.trans h1)
    · exact .inl (h1 ▸ h)
    · exact .inl (h ▸ h1)
    · exact .inr ⟨h1.trans h, h1'.trans h'⟩
  · have h1 := (mem_filter.mp hi).2
    rcases h1 with h1 | ⟨-,h1⟩ <;> exact lt_irrefl _ h1

theorem rank_injective : Function.Injective (rank η) := fun i j h => by
  by_contra hij
  have h1 : Before η i j ∨ Before η j i := by
    unfold Before
    rcases lt_trichotomy (η i) (η j) with h1 | h1 | h1
    · exact .inr (.inl h1)
    · rcases lt_or_gt_of_ne hij with h2 | h2
      · exact .inl (.inr ⟨h1,h2⟩)
      · exact .inr (.inr ⟨h1.symm,h2⟩)
    · exact .inl (.inl h1)
  rcases h1 with h1 | h1
  · exact (rank_strict h1).ne h
  · exact (rank_strict h1).ne' h

/-- At most `m` labels have a rank below `m`. -/
theorem card_rank_lt (m : ℕ) : #{i | rank η i < m} ≤ m := by
  have h := card_le_card_of_injOn (rank η) (s := ({i | rank η i < m} : Finset (Fin n)))
    (t := range m) (fun i hi => mem_coe.mpr (mem_range.mpr (mem_filter.mp hi).2)) rank_injective.injOn
  rwa [card_range] at h

theorem card_above_le (i : Fin n) : #{a | η i < η a} ≤ rank η i :=
  card_le_card fun a ha => mem_filter.mpr ⟨mem_univ a, .inl (mem_filter.mp ha).2⟩

theorem rank_lt_card (i : Fin n) : rank η i < #{a | η i ≤ η a} := by
  refine card_lt_card (ssubset_iff_of_subset (fun a ha => ?_) |>.mpr
    ⟨i, mem_filter.mpr ⟨mem_univ i, le_rfl⟩, fun hi => ?_⟩)
  · rcases (mem_filter.mp ha).2 with h | ⟨h,-⟩
    · exact mem_filter.mpr ⟨mem_univ a, h.le⟩
    · exact mem_filter.mpr ⟨mem_univ a, h.ge⟩
  · rcases (mem_filter.mp hi).2 with h1 | ⟨-,h1⟩ <;> exact lt_irrefl _ h1

/-- The choices of the `b` new slots of a table with `b + k` slots. -/
abbrev Pick (b k : ℕ) : Type := {S : Finset (Fin (b+k)) // #S = b}

namespace Pick

variable {b k : ℕ} {V : Type}

/-- The new slots and the old slots, both in increasing order. -/
def equiv (S : Pick b k) : Fin b ⊕ Fin k ≃ Fin (b+k) :=
  finSumEquivOfFinset S.2 (by rw [card_compl, S.2, Fintype.card_fin, Nat.add_sub_cancel_left])

theorem equiv_inl_mem (S : Pick b k) (a : Fin b) : S.equiv (.inl a) ∈ S.1 := by
  rw [equiv, finSumEquivOfFinset_inl]
  exact orderEmbOfFin_mem _ _ _

theorem equiv_inr_notMem (S : Pick b k) (c : Fin k) : S.equiv (.inr c) ∉ S.1 := by
  rw [equiv, finSumEquivOfFinset_inr]
  exact mem_compl.mp (orderEmbOfFin_mem _ _ _)

theorem card_pick (b k : ℕ) : Fintype.card (Pick b k) = (b+k).choose b := by
  rw [Fintype.card_subtype]
  have h : ({S : Finset (Fin (b+k)) | #S = b} : Finset _) = powersetCard b univ := by
    ext S; simp [mem_powersetCard]
  rw [h, card_powersetCard, card_univ, Fintype.card_fin]

/-- The values at the new and at the old slots. -/
def split (S : Pick b k) : (Fin (b+k) → V) ≃ (Fin b → V) × (Fin k → V) :=
  (Equiv.arrowCongr S.equiv.symm (Equiv.refl V)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem split_apply (S : Pick b k) (z : Fin (b+k) → V) :
    S.split z = (fun a => z (S.equiv (.inl a)), fun c => z (S.equiv (.inr c))) := rfl

/-- The old slots with two of them exchanged. -/
def swapped (S : Pick b k) (s c : Fin k) : (Fin (b+k) → V) ≃ (Fin b → V) × (Fin k → V) :=
  S.split.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.swap s c) (Equiv.refl V)))

theorem swapped_apply (S : Pick b k) (s c : Fin k) (z : Fin (b+k) → V) :
    S.swapped s c z = (fun a => z (S.equiv (.inl a)),
      fun i => z (S.equiv (.inr (Equiv.swap s c i)))) := by
  simp [swapped, split_apply, Equiv.arrowCongr, Function.comp_def, Equiv.symm_swap]

/-- The choices whose new labels all have a rank below `m`. -/
theorem card_low (η : Fin (b+k) → ℕ) (m : ℕ) :
    #{S : Pick b k | ∀ i ∈ S.1, rank η i < m} ≤ m ^ b := by
  have h := card_le_card_of_injOn (fun S : Pick b k => S.1)
    (s := ({S : Pick b k | ∀ i ∈ S.1, rank η i < m} : Finset _))
    (t := powersetCard b ({i | rank η i < m} : Finset (Fin (b+k)))) (fun S hS => by
      rw [mem_coe, mem_powersetCard]
      exact ⟨fun i hi => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hS).2 i hi⟩, S.2⟩)
    (fun S _ S' _ h => Subtype.ext h)
  rw [card_powersetCard] at h
  exact h.trans ((Nat.choose_le_choose b (card_rank_lt m)).trans (Nat.choose_le_pow m b))

/-- The new slot with the largest rank. -/
theorem exists_lead [NeZero b] (S : Pick b k) (η : Fin (b+k) → ℕ) :
    ∃ a : Fin b, ∀ i ∈ S.1, rank η i ≤ rank η (S.equiv (.inl a)) := by
  obtain ⟨a,-,ha⟩ := exists_max_image univ (fun a : Fin b => rank η (S.equiv (.inl a)))
    ⟨0, mem_univ 0⟩
  refine ⟨a, fun i hi => ?_⟩
  obtain ⟨c,rfl⟩ := S.equiv.surjective i
  cases c with
  | inl a' => exact ha a' (mem_univ a')
  | inr c => exact absurd hi (S.equiv_inr_notMem c)

/-- The new slot with the largest rank. -/
def lead [NeZero b] (S : Pick b k) (η : Fin (b+k) → ℕ) : Fin b := (S.exists_lead η).choose

theorem lead_spec [NeZero b] (S : Pick b k) (η : Fin (b+k) → ℕ) {i : Fin (b+k)} (hi : i ∈ S.1) :
    rank η i ≤ rank η (S.equiv (.inl (S.lead η))) := (S.exists_lead η).choose_spec i hi

/-- The first slot of a table. -/
def origin (b k : ℕ) [NeZero b] : Fin (b+k) := ⟨0, by have := NeZero.pos b; omega⟩

theorem equiv_zero_of_mem [NeZero b] (S : Pick b k) (h : origin b k ∈ S.1) :
    S.equiv (.inl 0) = origin b k := by
  rw [equiv, finSumEquivOfFinset_inl]
  have h1 := orderEmbOfFin_zero S.2 (NeZero.pos b)
  refine (congrArg (S.1.orderEmbOfFin S.2) (Fin.ext rfl)).trans (h1.trans ?_)
  refine le_antisymm (min'_le _ _ h) (le_min' _ _ _ fun i _ => ?_)
  exact Fin.mk_le_of_le_val (Nat.zero_le _)

theorem equiv_zero_of_notMem [NeZero b] (S : Pick b k) (h : origin b k ∉ S.1) (hk : 0 < k) :
    S.equiv (.inr ⟨0,hk⟩) = origin b k := by
  rw [equiv, finSumEquivOfFinset_inr]
  have h1 := orderEmbOfFin_zero (s := S.1ᶜ) (k := k)
    (by rw [card_compl, S.2, Fintype.card_fin, Nat.add_sub_cancel_left]) hk
  refine h1.trans (le_antisymm (min'_le _ _ (mem_compl.mpr h)) (le_min' _ _ _ fun i _ => ?_))
  exact Fin.mk_le_of_le_val (Nat.zero_le _)

end Pick

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
