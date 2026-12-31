module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Exact discrete averaging for the remote functional. A simultaneous
translation moves a single finite difference from one factor to the other.
Iterating the identity avoids an infinite Fourier expansion of the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Opposite one-step translations on the two observables. -/
structure Step (E : Type*) [AddCommGroup E] [Module ℝ E] where
  T : Module.End ℝ E
  B : Module.End ℝ E

namespace Step

variable (p : Step E)

def linked (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop := ∀ X Y, b (p.T X) Y = b X (p.B Y)

/-- Every partial average uses the full length as its denominator. -/
def average (n l : ℕ) (X : E) := (n:ℝ)⁻¹ • ∑ j ∈ range l, (p.T ^ j) X

def difference (n : ℕ) (Y : E) := (n:ℝ) • (Y - p.B Y)

theorem average_sub (n l : ℕ) (X : E) :
    p.average n l X - p.T (p.average n l X) = (n:ℝ)⁻¹ • (X - (p.T ^ l) X) := by
  rw [average,map_smul,map_sum,← smul_sub,← sum_sub_distrib]
  congr 1
  have he := sum_range_sub (fun j => (p.T ^ j) X) l
  rw [pow_zero,one_apply_eq_self] at he
  simp only [pow_succ',mul_apply_eq_comp] at he
  rw [← neg_sub ((p.T ^ l) X) X, ← he, ← sum_neg_distrib]
  simp only [neg_sub]

variable {p : Step E} {b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {n : ℕ}

theorem linked.pair (hp : p.linked b) (hn : 0 < n) (l : ℕ) (X Y : E) :
    b (p.average n l X) (p.difference n Y) = b X Y - b ((p.T ^ l) X) Y := by
  rw [difference,map_smul,map_sub,← hp,← LinearMap.sub_apply,← map_sub,
    average_sub,map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,
    smul_smul,mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne',one_smul]

theorem linked.identity (hp : p.linked b) (hn : 0 < n) (X Y : E) :
    b X Y = b (p.average n n X) Y +
      (n:ℝ)⁻¹ * ∑ l ∈ range n, b (p.average n l X) (p.difference n Y) := by
  simp only [hp.pair hn, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [average,map_smul,LinearMap.smul_apply,map_sum,LinearMap.sum_apply,smul_eq_mul]
  field_simp
  ring

theorem linked.bound (hp : p.linked b) (hn : 0 < n) {X Y : E} {C : ℝ}
    (h₀ : |b (p.average n n X) Y| ≤ C)
    (h₁ : ∀ l < n, |b (p.average n l X) (p.difference n Y)| ≤ C) :
    |b X Y| ≤ 2*C := by
  rw [hp.identity hn, two_mul]
  refine (abs_add_le ..).trans (add_le_add h₀ ?_)
  rw [abs_mul, abs_of_pos (by positivity : 0 < (n:ℝ)⁻¹)]
  apply (inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun l hl => h₁ l (mem_range.mp hl)).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]

end Step

/-- Successive partial averages on the near side. -/
inductive Smooth (n : ℕ) : List (Step E) → E → E → Prop
  | nil (X : E) : Smooth n [] X X
  | cons {p : Step E} {L : List (Step E)} {l : ℕ} {X U : E}
      (hl : l ≤ n) (h : Smooth n L (p.average n l X) U) : Smooth n (p :: L) X U

/-- The far side receives a normalized difference or the identity at
each step. There are no other operators on that side. -/
inductive Trial (n : ℕ) : List (Step E) → E → E → Prop
  | nil (Y : E) : Trial n [] Y Y
  | keep {p : Step E} {L : List (Step E)} {Y Z : E}
      (h : Trial n L Y Z) : Trial n (p :: L) Y Z
  | diff {p : Step E} {L : List (Step E)} {Y Z : E}
      (h : Trial n L (p.difference n Y) Z) : Trial n (p :: L) Y Z

theorem averaging {b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {n : ℕ} {L : List (Step E)} {X Y : E} {C : ℝ}
    (hn : 0 < n) (hb : ∀ p ∈ L, p.linked b)
    (h : ∀ U Z, Smooth n L X U → Trial n L Y Z → |b U Z| ≤ C) :
    |b X Y| ≤ (2:ℝ)^L.length * C := by
  induction L generalizing X Y with
  | nil => simpa using h X Y (.nil _) (.nil _)
  | cons p L ih =>
    have hd {x y : E} := ih (X := x) (Y := y) (fun q hq => hb q (List.mem_cons_of_mem _ hq))
    rw [List.length_cons,pow_succ',mul_assoc]
    exact (hb p (List.mem_cons_self ..)).bound hn
      (hd fun _ _ hu hz => h _ _ (.cons le_rfl hu) (.keep hz))
      (fun _ hl => hd fun _ _ hu hz => h _ _ (.cons hl.le hu) (.diff hz))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
end
