module

public import ONModel3D.StatisticalMechanics.LeeYang.Closed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! The arithmetic and geometric means of the root parameters, replica/ward.md (2).
A polynomial with nonnegative coefficients and no zero in the upper half plane is a
product of factors `1 + b t` with `b ≥ 0`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph

open Polynomial

/-- The product of nonnegative numbers is at most the power of their mean. -/
theorem prod_le_mean {S : Multiset ℝ} (h : ∀ b ∈ S, 0 < b) (hS : S.card ≠ 0) :
    S.prod ≤ (S.sum / S.card) ^ S.card := by
  have hs : 0 < S.sum := by
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hS)
    exact (h b hb).trans_le (Multiset.single_le_sum (fun c hc => (h c hc).le) b hb)
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hS
  set m := S.sum / S.card
  have hm : 0 < m := div_pos hs hc
  have hp : (S.map fun b => b / m).prod ≤ (S.map fun b => Real.exp (b / m - 1)).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun b hb => (div_pos (h b hb) hm).le) fun b _ => by
      have := Real.add_one_le_exp (b / m - 1)
      linarith
  have he : (S.map fun b => Real.exp (b / m - 1)).prod = 1 := by
    have h1 : (S.map fun b => Real.exp (b / m - 1)).prod =
        Real.exp (S.map fun b => b / m - 1).sum := by
      rw [Real.exp_multiset_sum, Multiset.map_map]
      rfl
    have h2 : (S.map fun b => b / m - 1).sum = S.sum / m - S.card := by
      rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one,
        Multiset.map_congr rfl fun b _ => div_eq_mul_inv b m, Multiset.sum_map_mul_right,
        Multiset.map_id', div_eq_mul_inv]
    rw [h1, h2, show S.sum / m = S.card by simp only [m]; field_simp, sub_self, Real.exp_zero]
  rw [he, Multiset.prod_map_div, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate,
    div_le_one (pow_pos hm _)] at hp
  exact hp

variable {A : ℝ[X]} {k : ℕ}

/-- The last coefficient against the first two. -/
theorem coeff_le (h0 : 0 < A.coeff 0) (hn : ∀ n, 0 ≤ A.coeff n) (hd : A.natDegree ≤ k)
    (hk : 1 ≤ k) (hs : ∀ z : ℂ, 0 < z.im → aeval z A ≠ 0) :
    A.coeff k / A.coeff 0 ≤ (A.coeff 1 / (k * A.coeff 0)) ^ k := by
  have hA : A ≠ 0 := fun h => by simp [h] at h0
  rcases hd.lt_or_eq with hlt | he
  · rw [coeff_eq_zero_of_natDegree_lt hlt, zero_div]
    exact pow_nonneg (div_nonneg (hn 1) (mul_nonneg (Nat.cast_nonneg _) h0.le)) _
  have hsp : A.Splits := by
    refine (LeeYang.splits_iff_complex_roots hA).mpr fun z hz => ?_
    by_contra hi
    rcases lt_or_gt_of_ne hi with h1 | h1
    · refine hs ((starRingEnd ℂ) z) (by simpa using h1) ?_
      rw [show aeval ((starRingEnd ℂ) z) A = (starRingEnd ℂ) (aeval z A) from
        aeval_conj A z, hz, map_zero]
    · exact hs z h1 hz
  have he0 : A.eval 0 = A.coeff 0 := (coeff_zero_eq_eval_zero A).symm
  have hroot : ∀ a ∈ A.roots, a < 0 := by
    intro a ha
    by_contra h1
    have h2 : A.coeff 0 ≤ A.eval a := by
      rw [eval_eq_sum_range]
      refine (le_of_eq (by simp)).trans (Finset.single_le_sum (f := fun n => A.coeff n * a ^ n)
        (fun n _ => mul_nonneg (hn n) (pow_nonneg (not_lt.mp h1) n))
        (Finset.mem_range.mpr (Nat.succ_pos A.natDegree)))
    rw [(mem_roots hA).mp ha] at h2
    exact h2.not_gt h0
  let S := A.roots.map fun a => (0 - a)⁻¹
  have hS : S.card = k := by
    rw [Multiset.card_map, ← hsp.natDegree_eq_card_roots, he]
  have h1 : A.coeff 1 / A.coeff 0 = S.sum := by
    have h := hsp.eval_derivative_div_eval_of_ne_zero (x := 0) (by rw [he0]; exact h0.ne')
    rw [he0, ← coeff_zero_eq_eval_zero, coeff_derivative] at h
    simpa [S] using h
  have h2 : A.coeff k / A.coeff 0 = S.prod := by
    have h := hsp.eval_eq_prod_roots 0
    rw [he0] at h
    have hl : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA
    rw [show A.coeff k = A.leadingCoeff by rw [leadingCoeff, he], h, Multiset.prod_map_inv,
      div_mul_cancel_left₀ hl]
  have hm := prod_le_mean (S := S) (fun b hb => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    exact inv_pos.mpr (by linarith [hroot a ha])) (by omega)
  rwa [hS, ← h1, ← h2, div_div, mul_comm (A.coeff 0)] at hm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph
end
