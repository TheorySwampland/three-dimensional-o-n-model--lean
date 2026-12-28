module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Quadrature
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp

/-! A mixed jet is a polynomial of degree at most `a+b` in the angular
variable. Pass from its exact Legendre average to the integer nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Finset Polynomial

/-- Polynomial recursion with `P` in place of `√2 X`. -/
def jetPoly (Δ : ℝ) (P : ℝ[X]) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => C (-2 * Δ) * jetPoly Δ P n + P *
      ∑ j ∈ range (n + 1), C ((n.choose j : ℝ) * (slope j : ℝ)) * jetPoly Δ P (n - j)
termination_by n => n
decreasing_by all_goals omega

theorem jetPoly_degree (Δ : ℝ) {P : ℝ[X]} (hp : P.natDegree ≤ 1) (n : ℕ) :
    (jetPoly Δ P n).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [jetPoly]
    | succ n =>
      rw [jetPoly]
      apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le _ _).trans ((ih n (by omega)).trans (by omega))
      · refine natDegree_mul_le.trans ?_
        rw [add_comm]
        refine Nat.add_le_add (natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)) hp
        exact (natDegree_C_mul_le _ _).trans ((ih (n - j) (by omega)).trans (by omega))

theorem jetPoly_eval (Δ : ℝ) {P : ℝ[X]} {x y : ℝ}
    (hp : P.eval x = Real.sqrt 2 * y) (n : ℕ) :
    (jetPoly Δ P n).eval x = jet Δ y n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [jetPoly, jet]
    | succ n =>
      rw [jetPoly, jet, eval_add, eval_mul, eval_C, ih n (by omega), eval_mul, hp, eval_finsetSum]
      congr 2
      exact sum_congr rfl fun j _ => by rw [eval_mul, eval_C, ih (n - j) (by omega)]

/-- Value before taking the angular average, at rescaled index `x`. -/
def sample (r : Row) (Δ E x : ℝ) : ℝ :=
  2 ^ (11 - (r.a + r.b)) *
    (jet Δ (E + x / Real.sqrt 2) r.a * jet Δ (E - x / Real.sqrt 2) r.b)

theorem block_quadrature {r : Row} (hr : r.a + r.b ≤ 11) (Δ E : ℝ) (l : ℕ) :
    (∑ j ∈ range 12, weight l j * sample r Δ E j) =
      (4 ^ 11 * (Nat.factorial 11 : ℝ)) * block r Δ E l := by
  let A := C (Real.sqrt 2 * E) + (X : ℝ[X])
  let B := C (Real.sqrt 2 * E) - (X : ℝ[X])
  let p := C ((2 : ℝ) ^ (11 - (r.a + r.b))) * (jetPoly Δ A r.a * jetPoly Δ B r.b)
  have hA : A.natDegree ≤ 1 := natDegree_add_le_of_degree_le (by rw [natDegree_C]; omega) (by simp)
  have hB : B.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by rw [natDegree_C, natDegree_X]; omega)
  have hd : p.natDegree ≤ 11 := (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
    ((Nat.add_le_add (jetPoly_degree Δ hA r.a) (jetPoly_degree Δ hB r.b)).trans hr))
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hev (x : ℝ) : p.eval x = sample r Δ E x := by
    have ha : A.eval x = Real.sqrt 2 * (E + x / Real.sqrt 2) := by
      simp only [A, eval_add, eval_C, eval_X]
      rw [mul_add, mul_div_cancel₀ _ hs]
    have hb : B.eval x = Real.sqrt 2 * (E - x / Real.sqrt 2) := by
      simp only [B, eval_sub, eval_C, eval_X]
      rw [mul_sub, mul_div_cancel₀ _ hs]
    simp only [p, eval_mul, eval_C, jetPoly_eval Δ ha, jetPoly_eval Δ hb, sample]
  have hq := quadrature l p hd
  simp only [hev] at hq
  rw [hq]
  simp only [sample, mul_div_cancel_left₀ _ hs, angular_mul, block]

/-- Linear combination evaluated at an integer node. -/
def atNode (c : List (ℤ × Row)) (g : Sector) (Δ E : ℝ) (j : ℕ) : ℝ :=
  (c.map fun p => (p.1 : ℝ) * (p.2.sign g : ℝ) * sample p.2 Δ E j).sum

theorem combine_quadrature {c : List (ℤ × Row)} (hc : ∀ p ∈ c, p.2.Admissible)
    (g : Sector) (Δ E : ℝ) (l : ℕ) :
    (∑ j ∈ range 12, weight l j * atNode c g Δ E j) =
      (4 ^ 11 * (Nat.factorial 11 : ℝ)) * combine c g Δ E l := by
  induction c with
  | nil => simp [atNode, combine]
  | cons p c ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp hc
    change (∑ j ∈ range 12, weight l j * ((p.1 : ℝ) * (p.2.sign g : ℝ) * sample p.2 Δ E j +
      atNode c g Δ E j)) =
        _ * ((p.1 : ℝ) * (p.2.sign g : ℝ) * block p.2 Δ E l + combine c g Δ E l)
    simp only [mul_add, sum_add_distrib, ih ht]
    congr 1
    rw [mul_left_comm _ ((p.1 : ℝ) * _), ← block_quadrature hp.2.1, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
