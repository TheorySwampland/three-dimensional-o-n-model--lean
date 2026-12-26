module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra.Pair
import Mathlib.Tactic

/-! At two specified vertices the counts of labelled orientations decrease
away from the central coefficient within either parity class. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra

variable {V : Type} [DecidableEq V] {x y i j : V} {l : List (V × V)}

private def Decreasing (d : V → ℤ) (l : List (V × V)) : Prop :=
  ∀ n : ℕ, walk l ((n + 2) • d) ≤ walk l (n • d)

private theorem parallel (e : V × V) (h : Decreasing (jump e) l) :
    Decreasing (jump e) (e :: l) := by
  intro n
  rw [walk, walk]
  apply add_le_add
  · simpa only [← succ_nsmul] using h (n + 1)
  · rw [succ_nsmul, add_sub_cancel_right]
    cases n with
    | zero => rw [zero_smul, zero_sub, walk_neg, Nat.zero_add, one_smul]
    | succ n =>
      rw [succ_nsmul (jump e) n, add_sub_cancel_right]
      exact h n

private theorem join_mono {d : V → ℤ} {r : List (List (V × V))}
    (hr : ∀ a ∈ r, Decreasing d a) (n : ℕ) :
    countJoins r ((n + 2) • d) ≤ countJoins r (n • d) := by
  induction r with
  | nil => exact le_rfl
  | cons a r ih =>
    exact add_le_add (hr a List.mem_cons_self n) (ih fun b hb => hr b (List.mem_cons_of_mem _ hb))

private theorem internal {d : V → ℤ} (hi : i ≠ j) (hd : d i = 0)
    (h : ∀ a : List (V × V), a.length = l.length → Decreasing d a) :
    Decreasing d ((i, j) :: l) := by
  intro n
  apply le_of_mul_le_mul_left _ (show 0 < degree i l + 1 from
    add_pos_of_nonneg_of_pos (degree_nonneg _ _) zero_lt_one)
  have hz (k : ℕ) : (k • d) i = 0 := by rw [Pi.smul_apply, hd, smul_zero]
  rw [pair_identity hi l (hz _), pair_identity hi l (hz _)]
  exact mul_le_mul_of_nonneg_left (join_mono (fun a ha => h a (joins_length i j l a ha)) n)
    zero_le_two

private theorem reduce_edge (x y i j : V)
    (h : ∀ a : List (V × V), a.length = l.length → Decreasing (jump (x, y)) a) :
    Decreasing (jump (x, y)) ((i, j) :: l) := by
  have hf := h l rfl
  by_cases hij : i = j
  · subst j
    intro n
    rw [walk, walk, jump_self, add_zero, add_zero, sub_zero, sub_zero]
    exact add_le_add (hf n) (hf n)
  by_cases hi : i = x ∨ i = y
  · by_cases hj : j = x ∨ j = y
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · contradiction
      · exact parallel _ hf
      · intro n
        rw [walk_flip j i, walk_flip j i]
        exact parallel _ hf n
      · contradiction
    · intro n
      rw [walk_flip j i, walk_flip j i]
      exact internal (Ne.symm hij) (jump_away (not_or.mp hj).1 (not_or.mp hj).2) h n
  · exact internal hij (jump_away (not_or.mp hi).1 (not_or.mp hi).2) h

theorem orientation_le (hxy : x ≠ y) (l : List (V × V)) (n : ℕ) :
    walk l ((n + 2) • jump (x, y)) ≤ walk l (n • jump (x, y)) := by
  suffices ∀ k : ℕ, ∀ a : List (V × V), a.length = k → Decreasing (jump (x, y)) a from
    this _ l rfl n
  intro k
  induction k with
  | zero =>
    intro a ha m
    have hn : (m + 2) • jump (x, y) ≠ 0 := by
      intro he
      have hv := congrFun he x
      rw [Pi.smul_apply, jump_left hxy, Pi.zero_apply, nsmul_eq_mul] at hv
      omega
    rw [List.length_eq_zero_iff.mp ha, walk, walk, ite_eq_right hn]
    split <;> norm_num
  | succ k ih =>
    rintro (_ | ⟨⟨i, j⟩, a⟩) ha
    · simp at ha
    have hl : a.length = k := Nat.succ.inj ha
    exact reduce_edge x y i j fun b hb => ih b (hb.trans hl)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra
