module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Order
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp

/-! The mean over a uniform order of a function of the set of the earlier
partners, positive/rankgraph.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank

open Finset Module

variable {V : Type} [DecidableEq V]

/-- The mean of `g` at the set of the partners before a vertex in a uniform order. -/
def average (g : Finset V → ℝ) (P : Finset V) : ℝ :=
  (∑ A ∈ P.powerset, ((#A).factorial * (#P - #A).factorial : ℕ) * g A) / (#P + 1).factorial

theorem average_step (g : Finset V → ℝ) (P : Finset V) :
    (#P + 1) * average g P = g P + ∑ p ∈ P, average g (P.erase p) := by
  have pos : ((#P).factorial : ℝ) ≠ 0 := by exact_mod_cast (#P).factorial_ne_zero
  have pos' : ((#P : ℝ) + 1) ≠ 0 := by positivity
  have h1 : ∀ p ∈ P, average g (P.erase p) =
      (∑ A ∈ (P.erase p).powerset, ((#A).factorial * (#P - 1 - #A).factorial : ℕ) * g A) /
        (#P).factorial := fun p hp => by
    rw [average, card_erase_of_mem hp, Nat.sub_add_cancel (card_pos.mpr ⟨p, hp⟩)]
  have h2 : ∑ p ∈ P, ∑ A ∈ (P.erase p).powerset,
        ((#A).factorial * (#P - 1 - #A).factorial : ℕ) * g A =
      ∑ A ∈ P.powerset.erase P, ((#A).factorial * (#P - #A).factorial : ℕ) * g A := by
    rw [sum_comm' (t' := P.powerset.erase P) (s' := fun A => P \ A)]
    · refine sum_congr rfl fun A hA => ?_
      rw [mem_erase, mem_powerset] at hA
      have lt : #A < #P := card_lt_card (hA.2.ssubset_of_ne hA.1)
      rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hA.2, ← mul_assoc]
      congr 1
      obtain ⟨k, hk⟩ : ∃ k, #P - #A = k + 1 := ⟨#P - #A - 1, by omega⟩
      rw [show #P - 1 - #A = k by omega, hk, Nat.factorial_succ]
      push_cast
      ring
    · intro p A
      simp only [mem_powerset, mem_erase, mem_sdiff, subset_erase]
      constructor
      · rintro ⟨hp, hA, hpA⟩
        exact ⟨⟨hp, hpA⟩, fun h => hpA (h ▸ hp), hA⟩
      · rintro ⟨⟨hp, hpA⟩, -, hA⟩
        exact ⟨hp, hA, hpA⟩
  rw [sum_congr rfl h1, ← sum_div, h2, average, Nat.factorial_succ,
    ← add_sum_erase _ _ (mem_powerset_self P)]
  simp only [Nat.sub_self, Nat.factorial_zero, mul_one]
  push_cast
  field_simp

theorem own_inter {T : V → V → Set (V → Fin 3 → ℝ)} {i : V} {Q : Finset V}
    (hQ : ∀ j, j ∉ Q → T i j = ∅) (P : Finset V) : own T i (P ∩ Q) = own T i P := by
  have e : {x : Fin 3 → ℝ | ∃ j ∈ P ∩ Q, ∃ w ∈ T i j, w i = x} =
      {x | ∃ j ∈ P, ∃ w ∈ T i j, w i = x} := by
    ext x
    constructor
    · rintro ⟨j, hj, w, hw, h⟩
      exact ⟨j, (mem_inter.mp hj).1, w, hw, h⟩
    · rintro ⟨j, hj, w, hw, h⟩
      refine ⟨j, mem_inter.mpr ⟨hj, ?_⟩, w, hw, h⟩
      by_contra hj'
      simp [hQ j hj'] at hw
  rw [own, own, e]

/-- Only the partners of a vertex matter. -/
theorem lower_extend {T : V → V → Set (V → Fin 3 → ℝ)} {i : V} {Q : Finset V}
    (hQ : ∀ j, j ∉ Q → T i j = ∅) (ψ : Finset V → ℝ)
    (h : ∀ P ⊆ Q, (#P + 1) * ψ P ≤ own T i P + ∑ p ∈ P, ψ (P.erase p)) :
    Lower T i fun P => ψ (P ∩ Q) := by
  intro P _
  have base := h (P ∩ Q) inter_subset_right
  rw [own_inter hQ] at base
  have split := sum_inter_add_sum_sdiff P Q fun p => ψ (P.erase p ∩ Q)
  have h1 : ∑ p ∈ P ∩ Q, ψ (P.erase p ∩ Q) = ∑ p ∈ P ∩ Q, ψ ((P ∩ Q).erase p) :=
    sum_congr rfl fun p _ => by rw [erase_inter]
  have h2 : ∑ p ∈ P \ Q, ψ (P.erase p ∩ Q) = #(P \ Q) * ψ (P ∩ Q) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p hp => ?_
    rw [erase_inter, erase_eq_of_notMem]
    exact fun h' => (mem_sdiff.mp hp).2 (mem_inter.mp h').2
  have c : (#(P ∩ Q) : ℝ) + #(P \ Q) = #P := by exact_mod_cast card_inter_add_card_sdiff P Q
  rw [h1, h2] at split
  simp only
  rw [← split, ← c]
  linarith

theorem lower_average {T : V → V → Set (V → Fin 3 → ℝ)} {i : V} {Q : Finset V}
    (hQ : ∀ j, j ∉ Q → T i j = ∅) :
    Lower T i fun P => average (fun A => own T i A) (P ∩ Q) :=
  lower_extend hQ _ fun P _ => (average_step _ P).le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank
end
