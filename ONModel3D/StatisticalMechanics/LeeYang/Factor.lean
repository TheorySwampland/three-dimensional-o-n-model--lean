module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-! Homogenize a split polynomial using its positive roots, counted
with multiplicity, continuity/cone-source.md, lines 48–67, (4). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Polynomial

theorem homogeneous_factors {p : ℝ[X]} {m : ℕ} (hp : p ≠ 0) (hd : p.natDegree = m)
    (hs : p.Splits) (hr : ∀ r ∈ p.roots, 0 < r) :
    ∃ r : Fin m → ℝ, (∀ i, 0 < r i) ∧ ∀ x y : ℝ,
      (∑ j ∈ Finset.range (m+1), p.coeff j * x^j * y^(m-j)) =
        p.leadingCoeff * ∏ i, (x - r i * y) := by
  have hl : p.roots.toList.length = m := by
    rw [Multiset.length_toList, ← (degree_eq_iff_natDegree_eq hp).mp (hs.degree_eq_card_roots hp), hd]
  obtain ⟨r,he⟩ : ∃ r : Fin m → ℝ, List.ofFn r = p.roots.toList := by
    rw [← hl]
    exact ⟨_, List.ofFn_get _⟩
  have hprod (a : ℝ) : p.eval a = p.leadingCoeff * ∏ i, (a - r i) := by
    have h : (List.ofFn r : Multiset ℝ) = p.roots := by rw [he, Multiset.coe_toList]
    rw [hs.eval_eq_prod_roots, ← h, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn,
      Fin.prod_ofFn]
    rfl
  refine ⟨r, fun i => hr _ ?_, fun x y => ?_⟩
  · rw [← Multiset.mem_toList, ← he]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  by_cases hy : y = 0
  · subst y
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self m))]
    · simp [← hd, coeff_natDegree]
    · intro j hj hjm
      have hn : m - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      rw [zero_pow hn, mul_zero]
  calc
    _ = p.eval (x/y) * y^m := by
      rw [eval_eq_sum_range, hd, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [pow_sub₀ _ hy hjm, div_pow, div_eq_mul_inv, mul_comm (y^m), mul_assoc,
        mul_assoc, mul_assoc]
    _ = p.leadingCoeff * ∏ i, (x - r i * y) := by
      rw [hprod, mul_assoc]
      have he' (i : Fin m) : x - r i * y = (x/y - r i) * y := by
        rw [sub_mul, div_mul_cancel₀ _ hy]
      simp only [he', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
