module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Result

/-! Finite Taylor expansion of the partition exponential, for an exponent without
constant term. The degree bound is local to a coefficient. See work/deficit.md, the
discrete remainder in the pair equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair

open Finset Table.Partition Table.Partition.Series Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)

open scoped Classical

variable {J : Type} [DecidableEq J] {X : Series J ℝ} {a : J} {B : Finset J}

theorem pow_short (hX : X ∅ = 0) {k : ℕ} (hB : #B < k) : (X^k) B = 0 := by
  induction k generalizing B with
  | zero => omega
  | succ k ih =>
    rw [pow_succ',Series.mul_apply]
    refine sum_eq_zero fun S hS => ?_
    rcases S.eq_empty_or_nonempty with rfl | h
    · rw [hX,zero_mul]
    · have h₁ := card_sdiff_of_subset (mem_powerset.mp hS)
      have h₂ := card_pos.mpr h
      have h₃ := card_le_card (mem_powerset.mp hS)
      rw [ih (by omega),mul_zero]

theorem slot_pow_succ (X : Series J ℝ) (ha : a ∉ B) (k : ℕ) :
    (X^(k+1)) (insert a B) = (k+1:ℝ) * (slot a X * X^k) B := by
  induction k generalizing B with
  | zero => simp [slot_apply _ ha]
  | succ k ih =>
    have h : (slot a (X^(k+1)) * X) B =
        (const (k+1:ℝ) * (slot a X * X^k) * X : Series J ℝ) B := by
      refine Series.mul_congr (fun S hS => ?_) fun _ _ => rfl
      have ha' : a ∉ S := fun h => ha (hS h)
      rw [slot_apply _ ha',ih ha',const_mul_apply]
    rw [pow_succ (n := k+1),mul_insert _ _ ha,Series.add_apply,h,
      mul_assoc (const (k+1:ℝ)),mul_assoc (slot a X),← pow_succ,const_mul_apply,
      mul_comm (X^(k+1)) (slot a X),Nat.cast_succ]
    ring

/-- Truncate after degree n, with the constant and the linear term included when n≥1. -/
def polynomial (n : ℕ) (X : Series J ℝ) :=
  ∑ k ∈ range (n+1), const ((k.factorial:ℝ)⁻¹) * X^k

theorem polynomial_empty (hX : X ∅ = 0) (n : ℕ) : polynomial n X ∅ = 1 := by
  rw [polynomial,Series.sum_apply,sum_range_succ']
  have h₁ : ∀ k, (X^(k+1)) ∅ = 0 := fun k => pow_short hX (by simp)
  simp [const_mul_apply,h₁,Series.one_apply]

theorem polynomial_insert (n : ℕ) (X : Series J ℝ) (ha : a ∉ B) :
    polynomial (n+1) X (insert a B) = (slot a X * polynomial n X) B := by
  rw [polynomial,Series.sum_apply,sum_range_succ',const_mul_apply,pow_zero,
    Series.one_apply,ite_eq_right (insert_nonempty _ _).ne_empty,mul_zero,add_zero,
    polynomial,mul_sum,Series.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [const_mul_apply,slot_pow_succ X ha,mul_left_comm (slot a X),const_mul_apply,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

/-- Once the truncation contains the degree of the coefficient it is exact. -/
theorem polynomial_eq (hX : X ∅ = 0) {n : ℕ} (hB : #B ≤ n) :
    polynomial n X B = expo X B := by
  induction n generalizing B with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hB)
    rw [he,polynomial_empty hX,expo_empty]
  | succ n ih =>
    rcases B.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · rw [polynomial_empty hX,expo_empty]
    have h₁ : #(B.erase a) ≤ n := by rw [card_erase_of_mem ha]; omega
    rw [← insert_erase ha,polynomial_insert _ _ (notMem_erase _ _),
      expo_insert _ (notMem_erase _ _)]
    exact Series.mul_congr (fun _ _ => rfl) fun S hS => ih ((card_le_card hS).trans h₁)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair
end
