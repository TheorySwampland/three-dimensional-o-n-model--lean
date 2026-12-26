module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Labelled orientations of a list of edges. The two signs of each edge are
counted separately, including both choices for a loop made by contraction. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra

variable {V : Type} [DecidableEq V]

/-- Unit divergence along an edge. -/
def jump (e : V × V) : V → ℤ := Pi.single e.1 1 - Pi.single e.2 1

theorem jump_swap (x y : V) : jump (y, x) = -jump (x, y) := by
  simp [jump]

theorem jump_self (x : V) : jump (x, x) = 0 := by simp [jump]

theorem jump_left {x y : V} (h : x ≠ y) : jump (x, y) x = 1 := by
  simp [jump, Pi.single_eq_of_ne h]

theorem jump_away {x y i : V} (hx : i ≠ x) (hy : i ≠ y) : jump (x, y) i = 0 := by
  simp [jump, Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hy]

theorem jump_sub (x y z : V) : jump (x, y) - jump (x, z) = jump (z, y) := by
  simp only [jump]
  abel

open scoped Classical in
def walk : List (V × V) → (V → ℤ) → ℝ
  | [], z => if z = 0 then 1 else 0
  | e :: l, z => walk l (z + jump e) + walk l (z - jump e)

theorem walk_neg (l : List (V × V)) (z : V → ℤ) : walk l (-z) = walk l z := by
  induction l generalizing z with
  | nil => rw [walk, walk, neg_eq_zero]
  | cons e l ih =>
    rw [walk, walk, show -z + jump e = -(z - jump e) by abel,
      show -z - jump e = -(z + jump e) by abel, ih, ih, add_comm]

theorem walk_flip (x y : V) (l : List (V × V)) (z : V → ℤ) :
    walk ((y, x) :: l) z = walk ((x, y) :: l) z := by
  rw [walk, walk, jump_swap x y, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

/-- Opposite end when an edge meets a given vertex exactly once. -/
def partner (i : V) (e : V × V) : Option V :=
  if e.1 = e.2 then none else
  if i = e.1 then some e.2 else if i = e.2 then some e.1 else none

theorem partner_none {i : V} {e : V × V} (h : partner i e = none) : jump e i = 0 := by
  rcases e with ⟨x, y⟩
  by_cases he : x = y
  · subst y
    rw [jump_self, Pi.zero_apply]
  have hx : i ≠ x := by intro hi; simp [partner, he, hi] at h
  have hy : i ≠ y := by intro hi; subst i; simp [partner, he, hx] at h
  exact jump_away hx hy

theorem partner_some {i x : V} {e : V × V} (h : partner i e = some x) :
    i ≠ x ∧ (e = (i, x) ∨ e = (x, i)) := by
  rcases e with ⟨a, b⟩
  by_cases he : a = b
  · simp [partner, he] at h
  by_cases ha : i = a
  · subst a
    simp [partner, he] at h
    subst x
    exact ⟨he, Or.inl rfl⟩
  by_cases hb : i = b
  · subst b
    simp [partner, he, ha] at h
    subst x
    exact ⟨ha, Or.inr rfl⟩
  simp [partner, he, ha, hb] at h

def degree (i : V) : List (V × V) → ℝ
  | [] => 0
  | e :: l => degree i l + if partner i e = none then 0 else 1

theorem degree_nonneg (i : V) (l : List (V × V)) : 0 ≤ degree i l := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    rw [degree]
    apply add_nonneg ih
    split <;> norm_num

/-- Replace the distinguished edge (i,y) and one other edge at i by a
single edge joining the remaining endpoints, once for each possible partner. -/
def joins (i y : V) : List (V × V) → List (List (V × V))
  | [] => []
  | e :: l =>
    let rest := (joins i y l).map (e :: ·)
    match partner i e with
    | none => rest
    | some x => ((x, y) :: l) :: rest

omit [DecidableEq V] in
theorem length_map_cons (e : V × V) {l : List (List (V × V))} {n : ℕ}
    (h : ∀ a ∈ l, a.length = n) (a) (ha : a ∈ l.map (e :: ·)) : a.length = n + 1 := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  rw [List.length_cons, h b hb]

theorem joins_length (i y : V) (l : List (V × V)) (a) (ha : a ∈ joins i y l) :
    a.length = l.length := by
  induction l generalizing a with
  | nil => simp [joins] at ha
  | cons e l ih =>
    rw [List.length_cons]
    cases h : partner i e with
    | none =>
      simp only [joins, h] at ha
      exact length_map_cons e ih a ha
    | some x =>
      simp only [joins, h, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact List.length_cons
      · exact length_map_cons e ih a ha

def countJoins (r : List (List (V × V))) (z : V → ℤ) : ℝ :=
  (r.map (fun l => walk l z)).sum

theorem countJoins_map (e : V × V) (r : List (List (V × V))) (z : V → ℤ) :
    countJoins (r.map (e :: ·)) z =
      countJoins r (z + jump e) + countJoins r (z - jump e) := by
  induction r with
  | nil => simp [countJoins]
  | cons l r ih =>
    change walk (e :: l) z + countJoins (r.map (e :: ·)) z =
      (walk l _ + countJoins r _) + (walk l _ + countJoins r _)
    rw [walk, ih]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra
