module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep.Branch

/-! Update branches one at a time, keeping every entry outside the
changed set fixed. The mass cost is uniform for sets of size at most twelve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C δ : ℝ}

variable {P Q : Side E → Row m} {i : Side E}

variable [Fintype V] [Fintype E] (u v : E → V) (t : E → ℝ) (n : Flow (Side E))

theorem finite (a : Scale m Δ b C δ) (hp : Valid P) (hq : Valid Q)
    (S : Finset (Side E))
    (h : ∀ j ∈ S, Change b C δ (Arrow.total n j) (P j) (Q j))
    (he : ∀ j ∉ S, P j = Q j) :
    density u v t n Δ P ≤ Real.exp 30000 ^ S.card * density u v t n Δ Q := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    have hpq : P = Q := funext fun j => he j (notMem_empty j)
    rw [hpq, card_empty, pow_zero, one_mul]
  | @insert i S hi ih =>
    let R := Function.update P i (Q i)
    have ri : R i = Q i := Function.update_self _ _ _
    have ro (j) (hj : j ≠ i) : R j = P j := Function.update_of_ne hj _ _
    have hr : Valid R := by
      intro j
      by_cases hj : j = i
      · rw [hj, ri]
        exact hq i
      rw [ro j hj]
      exact hp j
    have h₁ : Change b C δ (Arrow.total n i) (P i) (R i) :=
      ri.symm ▸ h i (mem_insert_self _ _)
    have h₂ (j) (hj : j ∈ S) : Change b C δ (Arrow.total n j) (R j) (Q j) := by
      rw [ro j (ne_of_mem_of_not_mem hj hi)]
      exact h j (mem_insert_of_mem hj)
    have h₃ (j) (hj : j ∉ S) : R j = Q j := by
      by_cases hji : j = i
      · rwa [hji]
      rw [ro j hji]
      exact he j (by simp [hji,hj])
    rw [card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (branch u v t n a hp hr h₁ (fun j hj => (ro j hj).symm)).trans
      (mul_le_mul_of_nonneg_left (ih hr h₂ h₃) (Real.exp_pos _).le)

theorem retained (a : Scale m Δ b C δ) (hp : Valid P) (hq : Valid Q)
    (S : Finset (Side E)) (hS : S.card ≤ 12)
    (h : ∀ j ∈ S, Change b C δ (Arrow.total n j) (P j) (Q j))
    (he : ∀ j ∉ S, P j = Q j) :
    density u v t n Δ P ≤ A * density u v t n Δ Q :=
  (finite u v t n a hp hq S h he).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) hS)
      (density_nonneg u v t n a.step hq))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep
end
