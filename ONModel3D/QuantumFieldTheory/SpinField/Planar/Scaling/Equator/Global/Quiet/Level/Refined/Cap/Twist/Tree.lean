module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Clip each increment to its own window. In the parent window
the two child increments telescope. Thus only the clipped terminal
increments and one strip charge at each node have to be estimated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Finset

variable {k N : ℕ} {x : ℂ} {C p q : ℝ}

def count (k n : ℕ) := k * 2^n

structure Tree (k N : ℕ) (x : ℂ) where
  incoming : ℕ → ℕ → ℂ
  clipped : ℕ → ℕ → ℂ
  start : ∑ j ∈ range (count k 0), incoming 0 j = x
  split : ∀ n < N, ∀ j < count k n,
    clipped n j = incoming (n+1) (2*j) + incoming (n+1) (2*j+1)

namespace Tree

variable (T : Tree k N x)

def charge (n j : ℕ) := T.clipped n j - T.incoming n j

def layer (n : ℕ) := ∑ j ∈ range (count k n), T.clipped n j

def fee (n : ℕ) := ∑ j ∈ range (count k n), T.charge n j

private theorem pair (m : ℕ) (f : ℕ → ℂ) :
    ∑ j ∈ range m, (f (2*j) + f (2*j+1)) = ∑ j ∈ range (2*m), f j := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [sum_range_succ,hm,Nat.mul_succ,sum_range_succ,sum_range_succ,add_assoc]

theorem next {n : ℕ} (hn : n < N) : T.layer n = T.layer (n+1) - T.fee (n+1) := by
  have hh := pair (count k n) (T.incoming (n+1))
  rw [show 2*count k n = count k (n+1) by unfold count; rw [pow_succ]; ring] at hh
  unfold layer fee charge
  rw [sum_sub_distrib,sub_sub_cancel,← hh]
  exact sum_congr rfl fun j hj => T.split n hn j (mem_range.mp hj)

theorem identity : x = T.layer N - ∑ n ∈ range (N+1), T.fee n := by
  suffices ∀ n ≤ N, x = T.layer n - ∑ i ∈ range (n+1), T.fee i from this N le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    rw [sum_range_one]
    simp only [layer,fee,charge,sum_sub_distrib,sub_sub_cancel,T.start]
  | succ n ih =>
    intro hn
    have he := ih (Nat.le_of_succ_le hn)
    rw [T.next hn] at he
    rw [sum_range_succ,add_comm _ (T.fee (n+1)),← sub_sub]
    exact he

structure Bound (C p q : ℝ) : Prop where
  leaf : ∀ j < count k N, ‖T.clipped N j‖ ≤ C*(p/2)^N
  step : ∀ n ≤ N, ∀ j < count k n, ‖T.charge n j‖ ≤ C*(p/2)^n*q^(N-n)

private theorem level {n : ℕ} {f : ℕ → ℂ} {r : ℝ} (h : ∀ j < count k n, ‖f j‖ ≤ r) :
    ‖∑ j ∈ range (count k n), f j‖ ≤ (k:ℝ)*2^n*r := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun j hj => h j (mem_range.mp hj))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,count]
  push_cast
  rfl

theorem estimate (h : T.Bound C p q) :
    ‖x‖ ≤ (k:ℝ)*C*(p^N + ∑ n ∈ range (N+1), p^n*q^(N-n)) := by
  have hl : ‖T.layer N‖ ≤ (k:ℝ)*C*p^N := by
    refine (level h.leaf).trans_eq ?_
    rw [div_pow]
    field_simp
  have hs (n : ℕ) (hn : n ∈ range (N+1)) : ‖T.fee n‖ ≤ (k:ℝ)*C*(p^n*q^(N-n)) := by
    refine (level (h.step n (Nat.le_of_lt_succ (mem_range.mp hn)))).trans_eq ?_
    rw [div_pow]
    field_simp
  have he := norm_sub_le (T.layer N) (∑ n ∈ range (N+1), T.fee n)
  rw [← T.identity] at he
  rw [mul_add,mul_sum]
  exact he.trans (add_le_add hl ((norm_sum_le _ _).trans (sum_le_sum hs)))

end Tree
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
end
