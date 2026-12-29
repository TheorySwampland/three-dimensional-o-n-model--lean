module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-! Exchange marked sets with a set one element smaller and a fresh
label. Sum over all fresh labels before applying the column bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price

open Finset

variable {ι : Type} [DecidableEq ι]

private theorem exchange (I : Finset ι) (n : ℕ) (F : Finset ι → ι → ℝ) :
    (∑ S ∈ I.powersetCard (n+1), ∑ i ∈ S, F (S.erase i) i) =
      ∑ T ∈ I.powersetCard n, ∑ i ∈ I \ T, F T i := by
  calc
    _ = ∑ S ∈ I.powersetCard (n+1), ∑ i ∈ I,
          if i ∈ S then F (S.erase i) i else 0 := by
      refine sum_congr rfl fun S hS => ?_
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powersetCard.mp hS).1]
    _ = ∑ T ∈ I.powersetCard n, ∑ i ∈ I, if i ∉ T then F T i else 0 := by
      rw [sum_comm,sum_comm (s := I.powersetCard n)]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter,← sum_filter]
      refine sum_bij' (fun S _ => S.erase i) (fun T _ => insert i T) ?_ ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨h,hi'⟩ := mem_filter.mp hS
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset ..).trans hs,
          by rw [card_erase_of_mem hi',hc,Nat.add_sub_cancel]⟩,notMem_erase _ _⟩
      · intro T hT
        obtain ⟨h,hi'⟩ := mem_filter.mp hT
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi hs,
          by rw [card_insert_of_notMem hi',hc]⟩,mem_insert_self ..⟩
      · exact fun _ h => insert_erase (mem_filter.mp h).2
      · exact fun _ h => erase_insert (mem_filter.mp h).2
      exact fun _ _ => rfl
    _ = _ := by simp only [← sum_filter,filter_notMem_eq_sdiff]

theorem factorial_step (I : Finset ι) (W : Finset ι → ℝ) (P : Finset ι → ι → ℝ)
    (A : ℝ) (hp : 0 ≤ A) (hw : ∀ S, 0 ≤ W S) (h₀ : W ∅ = 1)
    (he : ∀ S, (S.card:ℝ) * W S ≤ ∑ j ∈ S, P (S.erase j) j * W (S.erase j))
    (k : ℕ) (hc : ∀ T ⊆ I, T.card < k → ∑ j ∈ I \ T, P T j ≤ A) :
    ∀ n ≤ k, (n.factorial:ℝ) * (∑ S ∈ I.powersetCard n, W S) ≤ A^n := by
  intro n hn
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    have hx : ((n:ℝ)+1) * (∑ S ∈ I.powersetCard (n+1), W S) ≤
        A * (∑ T ∈ I.powersetCard n, W T) := by
      rw [mul_sum]
      have hstep (S) (hS : S ∈ I.powersetCard (n+1)) :
          ((n:ℝ)+1) * W S ≤ ∑ j ∈ S, P (S.erase j) j * W (S.erase j) := by
        simpa only [(mem_powersetCard.mp hS).2,Nat.cast_add,Nat.cast_one] using he S
      refine (sum_le_sum hstep).trans ?_
      rw [exchange I n (fun T j => P T j * W T),mul_sum]
      refine sum_le_sum fun T hT => ?_
      rw [← sum_mul]
      obtain ⟨h,hc'⟩ := mem_powersetCard.mp hT
      exact mul_le_mul_of_nonneg_right (hc _ h (by omega)) (hw _)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega)) hp)
    rw [mul_comm ((n:ℝ)+1),mul_assoc,mul_left_comm A]
    exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n.factorial)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price
