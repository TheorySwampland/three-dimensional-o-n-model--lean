module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset

/-! Families of permutations are counted by the set of the points they move. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric

open Finset

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The points moved by a family of permutations. -/
def moved (τ : J → Equiv.Perm I) : Finset I := univ.filter fun i => ∃ b, τ b i ≠ i

theorem card_moved_le (S : Finset I) :
    #(univ.filter fun τ : J → Equiv.Perm I => moved τ = S) ≤
      (Fintype.card I ^ Fintype.card J) ^ #S := by
  classical
  have e : #(univ.filter fun τ : J → Equiv.Perm I => moved τ = S) ≤
      Fintype.card (J → {π : Equiv.Perm I // ∀ i, ¬i ∈ S → π i = i}) := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_le_of_injective
      (fun τ b => ⟨τ.1 b, fun i hi => by_contra fun n => hi (τ.2 ▸ by simp [moved]; exact ⟨b, n⟩)⟩) ?_
    intro τ τ' h
    ext b : 2
    exact congrArg Subtype.val (congrFun h b)
  refine e.trans ?_
  rw [Fintype.card_fun, ← Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (· ∈ S)),
    Fintype.card_perm, Fintype.card_coe, ← pow_mul, mul_comm (Fintype.card J), pow_mul]
  refine Nat.pow_le_pow_left ((Nat.factorial_le_pow _).trans ?_) _
  exact Nat.pow_le_pow_left (card_le_univ S) _

/-- The generating sum of the number of moved points. -/
theorem sum_moved_le {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 ≤ ε) :
    ∑ τ : J → Equiv.Perm I, ∏ i, (if ∃ b, τ b i ≠ i then ε else m) ≤
      (m + (Fintype.card I : ℝ) ^ Fintype.card J * ε) ^ Fintype.card I := by
  classical
  have e (τ : J → Equiv.Perm I) : ∏ i, (if ∃ b, τ b i ≠ i then ε else m) =
      ε ^ #(moved τ) * m ^ (Fintype.card I - #(moved τ)) := by
    rw [prod_ite, prod_const, prod_const]
    congr 2
    rw [← compl_filter, card_compl]; rfl
  simp_rw [e]
  rw [← sum_fiberwise univ (fun τ : J → Equiv.Perm I => moved τ), add_comm m,
    ← Fintype.sum_pow_mul_eq_add_pow]
  refine sum_le_sum fun S _ => ?_
  rw [sum_congr rfl (g := fun _ => ε ^ #S * m ^ (Fintype.card I - #S)) fun τ hτ => by
    rw [(mem_filter.1 hτ).2], sum_const, nsmul_eq_mul, mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hm _)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε _)
  exact_mod_cast card_moved_le S

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric
end
