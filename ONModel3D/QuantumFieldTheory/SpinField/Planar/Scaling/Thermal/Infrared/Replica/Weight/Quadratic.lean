module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Bipartite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Allocate one factor per labelled vertex in a doubled
slot. A short internal edge is allowed precisely when the two labels
of the original slot had opposite signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight

open Finset

def cost (s : Bool) (H : Fin 4 → Fin 4 → ℝ) :=
  (if s then H 0 1 * H 2 3 else 0) + H 0 2 * H 1 3 + H 0 3 * H 1 2

variable {H : Fin 4 → Fin 4 → ℝ} {q : Fin 4 → Bool} {s : Bool}
    (hh : ∀ i j, 1 ≤ H i j) (hs : ∀ i j, H i j = H j i)

def Covers (q : Fin 4 → Bool) (H : Fin 4 → Fin 4 → ℝ) (w : Fin 4 → ℝ) :=
  ∀ i j, q i ≠ q j → H i j ≤ w i * w j

private theorem order {w : Fin 4 → ℝ}
    (h : ∀ i j, i < j → q i ≠ q j → H i j ≤ w i * w j)
    (hs : ∀ i j, H i j = H j i) : Covers q H w := by
  intro i j hij
  rcases lt_or_gt_of_ne (ne_of_apply_ne _ hij) with hl|hl
  · exact h i j hl hij
  rw [hs i j,mul_comm]
  exact h j i hl hij.symm

private theorem four (w : Fin 4 → ℝ) {a b c d : ℝ} (he : w = ![a,b,c,d])
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) : ∀ i, 1 ≤ w i := by
  subst w
  intro i
  fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd

private theorem mul (a b c d : ℝ) : (∏ i : Fin 4, ![a,b,c,d] i) = a*b*c*d := by
  simp [Fin.prod_univ_succ,mul_assoc]

include hh hs in
theorem assign (h₁ : q 0 ≠ q 1 ↔ s = true) (h₂ : q 2 ≠ q 3 ↔ s = true) :
    ∃ w : Fin 4 → ℝ, (∀ i, 1 ≤ w i) ∧ Covers q H w ∧ ∏ i, w i ≤ cost s H := by
  have hp (i j : Fin 4) := zero_le_one.trans (hh i j)
  cases s with
  | false =>
    obtain ⟨a,b,c,d,ha,hb,hc,hd,hx,hy,hz,ht,he⟩ :=
      bipartite (hh 0 2) (hh 0 3) (hh 1 2) (hh 1 3)
    simp only [Bool.false_eq_true,iff_false,not_not] at h₁ h₂
    refine ⟨![a,b,c,d],four _ rfl ha hb hc hd,order ?_ hs,?_⟩
    · intro i j hij hn
      fin_cases i <;> fin_cases j <;> first
      | exact (not_lt_of_ge (by decide) hij).elim
      | exact (hn h₁).elim
      | exact (hn h₂).elim
      | exact hx
      | exact hy
      | exact hz
      | exact ht
    rw [mul,he,cost,ite_eq_right (by decide),zero_add]
  | true =>
    simp only [iff_true] at h₁ h₂
    rcases eq_or_ne (q 0) (q 2) with h₃|h₃
    · have h₄ : q 1 = q 3 := by
        revert h₁ h₂ h₃
        cases q 0 <;> cases q 1 <;> cases q 2 <;> cases q 3 <;> decide
      obtain ⟨a,c,b,d,ha,hc,hb,hd,hx,hy,hz,ht,he⟩ :=
        bipartite (hh 0 1) (hh 0 3) (hh 2 1) (hh 2 3)
      rw [hs 2 1] at he hz
      rw [mul_comm c b] at hz
      refine ⟨![a,b,c,d],four _ rfl ha hb hc hd,order ?_ hs,?_⟩
      · intro i j hij hn
        fin_cases i <;> fin_cases j <;> first
        | exact (not_lt_of_ge (by decide) hij).elim
        | exact (hn h₃).elim
        | exact (hn h₄).elim
        | exact hx
        | exact hy
        | exact hz
        | exact ht
      rw [mul,cost,ite_eq_left rfl,show a*b*c*d = a*c*b*d by ring,he]
      exact add_le_add_left (le_add_of_nonneg_right (mul_nonneg (hp 0 2) (hp 1 3))) _
    have h₄ : q 1 = q 2 ∧ q 0 = q 3 := by
      revert h₁ h₂ h₃
      cases q 0 <;> cases q 1 <;> cases q 2 <;> cases q 3 <;> decide
    obtain ⟨a,d,b,c,ha,hd,hb,hc,hx,hy,hz,ht,he⟩ :=
      bipartite (hh 0 1) (hh 0 2) (hh 3 1) (hh 3 2)
    rw [hs 3 1] at he hz
    rw [hs 3 2] at he ht
    rw [mul_comm d b] at hz
    rw [mul_comm d c] at ht
    refine ⟨![a,b,c,d],four _ rfl ha hb hc hd,order ?_ hs,?_⟩
    · intro i j hij hn
      fin_cases i <;> fin_cases j <;> first
      | exact (not_lt_of_ge (by decide) hij).elim
      | exact (hn h₄.1).elim
      | exact (hn h₄.2).elim
      | exact hx
      | exact hy
      | exact hz
      | exact ht
    rw [mul,cost,ite_eq_left rfl,show a*b*c*d = a*d*b*c by ring,he]
    exact le_add_of_nonneg_right (mul_nonneg (hp 0 3) (hp 1 2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight
end
