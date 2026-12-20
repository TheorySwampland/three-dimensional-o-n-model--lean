module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! The second and fourth moments of independent signs in the finite direction
law of ising-ii/random.md, lines 36–58, equation (4). -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem sum_flip (i : ι) (F : (ι → Bool) → ℝ)
    (hF : ∀ ω, F (fun j => if i = j then !(ω j) else ω j) = -F ω) :
    ∑ ω, F ω = 0 := by
  let flip (ω : ι → Bool) (j : ι) := if i = j then !(ω j) else ω j
  have hf : Function.Involutive flip := by
    intro ω
    funext j
    by_cases h : i = j <;> simp [flip, h]
  have h : (∑ ω, F (flip ω)) = ∑ ω, F ω := Equiv.sum_comp (hf.toPerm flip) F
  have he (ω) : F (flip ω) = -F ω := hF ω
  simp only [he, Finset.sum_neg_distrib] at h
  linarith

theorem sum_sign_mul (i j : ι) :
    (∑ ω : ι → Bool, sign (ω i) * sign (ω j)) =
      (Fintype.card (ι → Bool) : ℝ) * (if i = j then (1 : ℝ) else 0) := by
  by_cases h : i = j
  · subst j
    simp [← sq, sign_sq]
  · rw [ite_eq_right h, mul_zero]
    exact sum_flip i _ fun ω => by simp [h, sign_not]

theorem sum_sign_four (i j k l : ι) :
    (∑ ω : ι → Bool, sign (ω i) * sign (ω j) * sign (ω k) * sign (ω l)) =
      (Fintype.card (ι → Bool) : ℝ) *
        (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 : ℝ) else 0) := by
  by_cases hij : i = j
  · subst j
    have he : ((i = i ∧ k = l) ∨ (i = k ∧ i = l) ∨ (i = l ∧ i = k)) ↔ k = l := by grind
    simp only [↓he, ← sq, sign_sq, one_mul]
    exact sum_sign_mul k l
  by_cases hik : i = k
  · subst k
    have he : ((i = j ∧ i = l) ∨ (i = i ∧ j = l) ∨ (i = l ∧ j = i)) ↔ j = l := by grind
    simp only [↓he]
    rw [← sum_sign_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_right_comm (sign (ω i)), ← sq, sign_sq, one_mul]
  by_cases hil : i = l
  · subst l
    have he : ((i = j ∧ k = i) ∨ (i = k ∧ j = i) ∨ (i = i ∧ j = k)) ↔ j = k := by grind
    simp only [↓he]
    rw [← sum_sign_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_right_comm, mul_right_comm (sign (ω i)), ← sq, sign_sq, one_mul]
  simp only [hij, hik, hil, false_and, or_self, ↓reduceIte, mul_zero]
  exact sum_flip i _ fun ω => by simp [hij, hik, hil, sign_not]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
