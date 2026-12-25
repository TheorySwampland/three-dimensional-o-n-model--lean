module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Check
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Every assignment of coplanar groups is visited by the enumeration of the
partitions of the nine directions. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank

open Finset

variable {V : Type} [DecidableEq V]

/-- The directions before `k` with the partner `v`. -/
def mask (s : ℕ → V) : ℕ → V → ℕ
  | 0, _ => 0
  | k+1, v => if s k = v then mask s k v ||| 2^k else mask s k v

/-- The partners of the directions before `k` in the order of their first use. -/
def part (s : ℕ → V) : ℕ → List V
  | 0 => []
  | k+1 => if s k ∈ part s k then part s k else part s k ++ [s k]

theorem testBit_mask (s : ℕ → V) (k : ℕ) (v : V) (a : ℕ) :
    (mask s k v).testBit a = true ↔ a < k ∧ s a = v := by
  induction k with
  | zero => simp [mask]
  | succ k ih =>
    by_cases h : s k = v
    · rw [mask, ite_eq_left h, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]
      constructor
      · rintro (⟨h1, h2⟩ | h1)
        · exact ⟨by omega, h2⟩
        · have : k = a := by simpa using h1
          subst this
          exact ⟨by omega, h⟩
      · rintro ⟨h1, h2⟩
        by_cases e : k = a
        · exact Or.inr (by simpa using e)
        · exact Or.inl ⟨by omega, h2⟩
    · rw [mask, ite_eq_right h, ih]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra h'
        obtain rfl : a = k := by omega
        exact h h2

theorem mask_lt (s : ℕ → V) (k : ℕ) (v : V) : mask s k v < 2^k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_contra h
  rw [Bool.not_eq_false, testBit_mask] at h
  omega

theorem mem_part (s : ℕ → V) (k : ℕ) (v : V) : v ∈ part s k ↔ ∃ a < k, s a = v := by
  induction k with
  | zero => simp [part]
  | succ k ih =>
    have e : (∃ a < k+1, s a = v) ↔ (∃ a < k, s a = v) ∨ s k = v := by
      constructor
      · rintro ⟨a, ha, h⟩
        by_cases e : a = k
        · exact Or.inr (e ▸ h)
        · exact Or.inl ⟨a, by omega, h⟩
      · rintro (⟨a, ha, h⟩ | h)
        exacts [⟨a, by omega, h⟩, ⟨k, by omega, h⟩]
    rw [e, ← ih, part]
    split_ifs with h
    · constructor
      · exact Or.inl
      · rintro (h' | rfl)
        exacts [h', h]
    · rw [List.mem_append, List.mem_singleton, eq_comm (a := v)]

theorem nodup_part (s : ℕ → V) (k : ℕ) : (part s k).Nodup := by
  induction k with
  | zero => simp [part]
  | succ k ih =>
    rw [part]
    split_ifs with h
    · exact ih
    · rw [List.nodup_append]
      refine ⟨ih, List.nodup_singleton _, ?_⟩
      intro a ha b hb e
      rw [List.mem_singleton] at hb
      exact h (hb ▸ e ▸ ha)

theorem mem_join_old {f f' : V → ℕ} {b : ℕ} {v : V} (off : ∀ w, w ≠ v → f' w = f w)
    (at_v : f' v = f v ||| b) (plane : rankCode (f' v) ≤ 2) (l : List V) (nd : l.Nodup) (hv : v ∈ l) :
    l.map f' ∈ join b (l.map f) := by
  induction l with
  | nil => simp at hv
  | cons x l ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons, List.map_cons, join]
    by_cases h : x = v
    · subst h
      have tail : l.map f' = l.map f :=
        List.map_congr_left fun w hw => off w fun e => nd.1 (e ▸ hw)
      have p : Nat.ble (rankCode (f x ||| b)) 2 = true := Nat.ble_eq.mpr (at_v ▸ plane)
      rw [p, Bool.cond_true, tail, at_v]
      exact List.mem_cons_self
    · have rest : f' x :: l.map f' ∈ (join b (l.map f)).map (f x :: ·) := by
        rw [off x h]
        exact List.mem_map_of_mem (ih nd.2 ((List.mem_cons.mp hv).resolve_left (Ne.symm h)))
      cases Nat.ble (rankCode (f x ||| b)) 2
      · exact rest
      · exact List.mem_cons_of_mem _ rest

omit [DecidableEq V] in
theorem mem_join_new {f f' : V → ℕ} {b : ℕ} {v : V} (off : ∀ w, w ≠ v → f' w = f w)
    (at_v : f' v = b) (l : List V) (hv : v ∉ l) : (l ++ [v]).map f' ∈ join b (l.map f) := by
  induction l with
  | nil => simp [join, at_v]
  | cons x l ih =>
    rw [List.mem_cons, not_or] at hv
    rw [List.cons_append, List.map_cons, List.map_cons, join, off x (Ne.symm hv.1)]
    have rest : f x :: (l ++ [v]).map f' ∈ (join b (l.map f)).map (f x :: ·) :=
      List.mem_map_of_mem (ih hv.2)
    cases Nat.ble (rankCode (f x ||| b)) 2
    · exact rest
    · exact List.mem_cons_of_mem _ rest

theorem check_step (s : ℕ → V) (plane : ∀ k ≤ 9, ∀ v, rankCode (mask s k v) ≤ 2) (k : ℕ)
    (hk : k ≤ 8) (h : check (k+1) ((part s (8-k)).map (mask s (8-k))) = true) :
    check k ((part s (9-k)).map (mask s (9-k))) = true := by
  rw [check, List.all_eq_true] at h
  apply h
  obtain ⟨a, ha⟩ : ∃ a, 8 - k = a := ⟨_, rfl⟩
  have ha' : 9 - k = a + 1 := by omega
  rw [ha, ha']
  have off : ∀ w, w ≠ s a → mask s (a+1) w = mask s a w := fun w hw => by
    rw [mask, ite_eq_right (Ne.symm hw)]
  have at_v : mask s (a+1) (s a) = mask s a (s a) ||| 2^a := by rw [mask, ite_eq_left rfl]
  rw [part]
  split_ifs with hm
  · exact mem_join_old off at_v (plane _ (by omega) _) _ (nodup_part s a) hm
  · apply mem_join_new off _ _ hm
    rw [at_v]
    have : mask s a (s a) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      by_contra h'
      rw [Bool.not_eq_false, testBit_mask] at h'
      exact hm ((mem_part s a _).mpr ⟨i, h'.1, h'.2⟩)
    rw [this, Nat.zero_or]

/-- The bound holds at the partition of every assignment with coplanar groups. -/
theorem leaf_of_plane (s : ℕ → V) (plane : ∀ k ≤ 9, ∀ v, rankCode (mask s k v) ≤ 2) :
    leaf ((part s 9).map (mask s 9)) = true := by
  have key : ∀ k ≤ 9, check (9-k) ((part s k).map (mask s k)) = true := by
    intro k hk
    induction k with
    | zero => exact check_all
    | succ k ih =>
      have h := ih (by omega)
      have := check_step s plane (8-k) (by omega)
      rw [show 8 - k + 1 = 9 - k by omega, show 8 - (8-k) = k by omega,
        show 9 - (8-k) = k+1 by omega] at this
      rw [show 9 - (k+1) = 8 - k by omega]
      exact this h
  exact key 9 le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank
end
