module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin

/-! Polarization by deleting subsets of labels. In the expansion of a
power, the signed sum over omitted labels cancels every choice that is
not onto. Surjectivity leaves exactly the permutations, also at order zero. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Polarization

open Finset

variable {k : ℕ}

private def missing (σ : Fin k → Fin k) := univ.filter fun i => ¬ ∃ j, σ j = i

private theorem mem_missing {σ : Fin k → Fin k} {i : Fin k} :
    i ∈ missing σ ↔ ¬ ∃ j, σ j = i := by simp only [missing, mem_filter, mem_univ, true_and]

private theorem missing_empty (σ : Fin k → Fin k) :
    missing σ = ∅ ↔ Function.Surjective σ := by
  simp [missing, Finset.filter_eq_empty_iff, Function.Surjective]

private theorem cancel (a : Fin k → ℂ) (σ : Fin k → Fin k) :
    (∑ s : Finset (Fin k), (-1 : ℂ) ^ s.card *
      ∏ i, if σ i ∈ sᶜ then a (σ i) else 0) =
      if missing σ = ∅ then ∏ i, a i else 0 := by
  have hsub : (missing σ).powerset ⊆ (univ : Finset (Finset (Fin k))) := subset_univ _
  rw [← Finset.sum_subset hsub]
  · have he (s : Finset (Fin k)) (hs : s ∈ (missing σ).powerset) :
        (∏ i, if σ i ∈ sᶜ then a (σ i) else 0) = ∏ i, a (σ i) := by
      refine prod_congr rfl fun i _ => ite_eq_left (mem_compl.mpr ?_)
      exact fun hi => mem_missing.mp (mem_powerset.mp hs hi) ⟨i,rfl⟩
    rw [sum_congr rfl (g := fun s => (-1 : ℂ) ^ s.card * ∏ i, a (σ i))
      (fun s hs => by rw [he s hs]), ← Finset.sum_mul]
    have hsign : (∑ s ∈ (missing σ).powerset, (-1 : ℂ) ^ s.card) =
        if missing σ = ∅ then 1 else 0 := by
      exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x := missing σ))
    rw [hsign]
    split
    · rename_i h
      rw [one_mul]
      have hs := (missing_empty σ).mp h
      exact (Equiv.ofBijective σ ⟨Finite.injective_iff_surjective.mpr hs, hs⟩).prod_comp a
    · exact zero_mul _
  · intro s _ hs
    obtain ⟨i, hi, hn⟩ := not_subset.mp (mt mem_powerset.mpr hs)
    obtain ⟨j, rfl⟩ := not_not.mp (mt mem_missing.mpr hn)
    rw [prod_eq_zero (mem_univ j) (ite_eq_right (mt mem_compl.mp (not_not.mpr hi))), mul_zero]

private def onto (k : ℕ) : Finset (Fin k → Fin k) :=
  univ.filter fun σ => missing σ = ∅

private theorem count_ne_zero (k : ℕ) : ((onto k).card : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
    ⟨id, mem_filter.mpr ⟨mem_univ _, (missing_empty _).mpr Function.surjective_id⟩⟩).ne'

/-- The empty set deletes no labels. At order zero the single coefficient
and the single empty product both equal one. -/
def coefficient (s : Finset (Fin k)) : ℂ :=
  ((onto k).card : ℂ)⁻¹ * (-1 : ℂ)^s.card

private theorem expand (a : Fin k → ℂ) (s : Finset (Fin k)) :
    (∑ i ∈ sᶜ, a i)^k =
      ∑ σ : Fin k → Fin k, ∏ i, if σ i ∈ sᶜ then a (σ i) else 0 := by
  conv_lhs => rw [← univ_inter sᶜ, ← sum_ite_mem, ← Fin.prod_const]
  exact Fintype.prod_sum (fun _ i : Fin k => if i ∈ sᶜ then a i else 0)

theorem product (a : Fin k → ℂ) :
    ∑ s : Finset (Fin k), coefficient s * (∑ i ∈ sᶜ, a i)^k = ∏ i, a i := by
  simp only [coefficient, mul_assoc, expand]
  rw [← Finset.mul_sum]
  conv_lhs =>
    rhs
    enter [2, s]
    rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [cancel]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (count_ne_zero k) _

theorem normalized (k : ℕ) :
    ∑ s : Finset (Fin k), coefficient s * (sᶜ.card : ℂ)^k = 1 := by
  simpa only [sum_const, nsmul_eq_mul, mul_one, prod_const_one] using product (fun _ : Fin k => 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Polarization
end
