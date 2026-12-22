module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Grid.Partition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted separated sampling in the argument of residence-power.md.
Each previously sampled point removes at most one small ball. If all
such balls have small weight, each new choice retains half the mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open Encounter
open scoped Classical

variable {A : Finset Site} {m l k : ℕ} {f : Site → ℝ}

def ballMass (A : Finset Site) (l : ℕ) (f : Site → ℝ) (x : Site) : ℝ :=
  ∑ y ∈ A, if dist y x < (l : ℝ) then f y else 0

def separated {A : Finset Site} {k : ℕ} (l : ℕ) (t : Fin k → A) : Prop :=
  Pairwise (fun i j => (l : ℝ) ≤ dist (t i).val (t j).val)

/-- Total weight of all ordered well-separated tuples. -/
def tuples (A : Finset Site) (k l : ℕ) (f : Site → ℝ) : ℝ :=
  ∑ t : Fin k → A, if separated l t then ∏ i, f (t i).val else 0

theorem tuples_nonneg (hf : ∀ x ∈ A, 0 ≤ f x) (k l : ℕ) : 0 ≤ tuples A k l f := by
  unfold tuples
  refine Finset.sum_nonneg fun t _ => ?_
  split
  · exact Finset.prod_nonneg fun i _ => hf _ (t i).property
  · exact le_rfl

private theorem free_mass (hf : ∀ x ∈ A, 0 ≤ f x)
    (hsmall : ∀ x ∈ A, (m : ℝ) * ballMass A l f x ≤ (∑ x ∈ A, f x) / 2)
    (hk : k ≤ m) (t : Fin k → A) :
    (∑ x ∈ A, f x) / 2 ≤
      ∑ y : A, if ∀ i, (l : ℝ) ≤ dist y.val (t i).val then f y.val else 0 := by
  let g (i : Fin k) (y : Site) := if dist y (t i).val < (l : ℝ) then f y else 0
  have hg (i : Fin k) (y : Site) (hy : y ∈ A) : 0 ≤ g i y := by
    unfold g
    split
    · exact hf y hy
    · exact le_rfl
  have hu : (∑ i, ∑ y ∈ A, g i y) ≤ (∑ x ∈ A, f x) / 2 := by
    by_cases h : k = 0
    · subst k
      simpa using div_nonneg (Finset.sum_nonneg hf) (by norm_num : (0:ℝ) ≤ 2)
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
      (fun i => ∑ y ∈ A, g i y) ⟨⟨0, Nat.pos_of_ne_zero h⟩, Finset.mem_univ _⟩
    have hb := Finset.sum_le_sum hj
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k : ℝ) ≤ m)
      (Finset.sum_nonneg (hg j))).trans (hsmall _ (t j).property))
  rw [Finset.sum_comm] at hu
  have hv : (∑ y ∈ A, f y) ≤ (∑ y ∈ A, ∑ i, g i y) +
      ∑ y ∈ A, if ∀ i, (l : ℝ) ≤ dist y (t i).val then f y else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y hy => ?_
    split
    · exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hg i y hy)
    · next h =>
      push Not at h
      obtain ⟨i,hi⟩ := h
      rw [add_zero]
      simpa only [g,ite_eq_left hi] using Finset.single_le_sum
        (s := Finset.univ) (f := fun j => g j y) (fun j _ => hg j y hy) (Finset.mem_univ i)
  rw [Finset.sum_subtype A (fun x => Iff.rfl)
    (fun y => if ∀ i, (l : ℝ) ≤ dist y (t i).val then f y else 0)] at hv
  linarith only [hu, hv]

private theorem separated_cons (l : ℕ) (x : A) (t : Fin k → A) :
    separated l (Fin.cons x t) ↔ separated l t ∧ ∀ i, (l : ℝ) ≤ dist x.val (t i).val := by
  constructor
  · intro h
    constructor
    · intro i j hij
      simpa using h (Fin.succ_injective _ |>.ne hij)
    · intro i
      simpa using h (Fin.succ_ne_zero i).symm
  · rintro ⟨ht,hx⟩ i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => simpa using hx j
    | succ i =>
      cases j using Fin.cases with
      | zero => simpa [dist_comm] using hx i
      | succ j => simpa using ht (show i ≠ j from fun h => hij (congrArg Fin.succ h))

private theorem tuple_step (hf : ∀ x ∈ A, 0 ≤ f x)
    (hsmall : ∀ x ∈ A, (m : ℝ) * ballMass A l f x ≤ (∑ x ∈ A, f x) / 2)
    (hk : k ≤ m) :
    (∑ x ∈ A, f x) / 2 * tuples A k l f ≤ tuples A (k + 1) l f := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => ↥A)
  unfold tuples
  rw [Finset.mul_sum, ← Equiv.sum_comp e, Fintype.sum_prod_type,
    Finset.sum_comm (s := (Finset.univ : Finset ↥A))]
  refine Finset.sum_le_sum fun t _ => ?_
  change _ ≤ ∑ y : A, if separated l (Fin.cons y t) then
    ∏ i, f ((Fin.cons y t : Fin (k+1) → ↥A) i).val else 0
  by_cases h : separated l t
  · simp only [separated_cons, h, true_and, ite_true, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    have hm := mul_le_mul_of_nonneg_right (free_mass hf hsmall hk t)
      (Finset.prod_nonneg (s := Finset.univ) (f := fun i => f (t i).val)
        fun i _ => hf _ (t i).property)
    simpa only [Finset.sum_mul, ite_mul, zero_mul] using hm
  · simp only [separated_cons, h, false_and, ite_false, mul_zero, Finset.sum_const_zero,
      le_refl]

theorem many_tuples (hf : ∀ x ∈ A, 0 ≤ f x)
    (hsmall : ∀ x ∈ A, (m : ℝ) * ballMass A l f x ≤ (∑ x ∈ A, f x) / 2) :
    (∑ x ∈ A, f x) ^ m ≤ 2 ^ m * tuples A m l f := by
  have h (k : ℕ) (hk : k ≤ m) : ((∑ x ∈ A, f x) / 2) ^ k ≤ tuples A k l f := by
    induction k with
    | zero =>
      have hv (t : Fin 0 → A) : separated l t := fun {i} => Fin.elim0 i
      simp [tuples,hv]
    | succ k ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (by omega))
        (div_nonneg (Finset.sum_nonneg hf) (by norm_num))).trans
        (tuple_step hf hsmall (by omega))
  have hh := h m le_rfl
  rw [div_pow, div_le_iff₀ (by positivity), mul_comm] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
