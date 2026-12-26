module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra.Walk
import Mathlib.Tactic

/-! Pair a distinguished half-edge with an opposite half-edge at an interior
vertex. For any balanced orientation the number of choices is half the degree. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra

variable {V : Type} [DecidableEq V]

private def marked (i : V) (a : V → ℤ) (l : List (V × V)) (z : V → ℤ) : ℝ :=
  (degree i l + (↑((z + a) i) : ℝ)) * walk l (z + a) +
  (degree i l - (↑((z - a) i) : ℝ)) * walk l (z - a)

private theorem marked_nil (i : V) (a z : V → ℤ) : marked i a [] z = 0 := by
  have he (w : V → ℤ) : ((w i : ℤ) : ℝ) * walk [] w = 0 := by
    rw [walk]
    split
    · subst w; simp
    · exact mul_zero _
  rw [marked, degree, zero_add, zero_sub, neg_mul, he, he, neg_zero, add_zero]

private theorem marked_cons (i : V) (a : V → ℤ) (e : V × V) (l : List (V × V)) (z : V → ℤ) :
    marked i a (e :: l) z =
      marked i a l (z + jump e) + marked i a l (z - jump e) +
      ((if partner i e = none then 0 else 1 : ℝ) - jump e i) *
        (walk l (z + (a + jump e)) + walk l (z - (a + jump e))) +
      ((if partner i e = none then 0 else 1 : ℝ) + jump e i) *
        (walk l (z + (a - jump e)) + walk l (z - (a - jump e))) := by
  simp only [marked, degree, walk, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub]
  rw [show z + jump e + a = z + a + jump e by abel,
    show z + jump e - a = z - a + jump e by abel,
    show z - jump e + a = z + a - jump e by abel,
    show z - jump e - a = z - a - jump e by abel,
    show z + (a + jump e) = z + a + jump e by abel,
    show z - (a + jump e) = z - a - jump e by abel,
    show z + (a - jump e) = z + a - jump e by abel,
    show z - (a - jump e) = z - a + jump e by abel]
  ring

private theorem marked_eq (i y : V) (l : List (V × V)) (z : V → ℤ) :
    marked i (jump (i, y)) l z = 2 * countJoins (joins i y l) z := by
  induction l generalizing z with
  | nil => simp [marked_nil, joins, countJoins]
  | cons e l ih =>
    rw [marked_cons, ih, ih]
    cases h : partner i e with
    | none =>
      simp only [h, ↓reduceIte, partner_none h, Int.cast_zero, joins, countJoins_map]
      ring
    | some x =>
      simp only [h, Option.some_ne_none, ↓reduceIte, joins]
      have hc (r : List (List (V × V))) :
          countJoins (((x, y) :: l) :: r) z = walk ((x, y) :: l) z + countJoins r z := rfl
      rw [hc, countJoins_map, walk]
      obtain ⟨hi, rfl | rfl⟩ := partner_some h
      · rw [jump_left hi, jump_sub, Int.cast_one]
        ring
      · rw [jump_swap i x, Pi.neg_apply, jump_left hi, ← sub_eq_add_neg (jump (i, y)) (jump (i, x)), jump_sub,
          Int.cast_neg, Int.cast_one]
        ring

theorem pair_identity {i y : V} (h : i ≠ y) (l : List (V × V)) {z : V → ℤ} (hz : z i = 0) :
    (degree i l + 1) * walk ((i, y) :: l) z = 2 * countJoins (joins i y l) z := by
  rw [← marked_eq, marked, walk, Pi.add_apply, Pi.sub_apply, jump_left h, hz]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra
