module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The number of the components: the root of the factorial comes only from the components with one
or two labels, research/phase-diagram/work/deficit-mirror.md, L4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset
open Table.Partition Table.Partition.Series

/-- The growth of the pairings of `k` labels. -/
def half (k : ℕ) : ℝ := (k:ℝ) ^ ((k:ℝ)/2)

theorem half_pos (k : ℕ) : 0 < half k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp [half]
  · exact Real.rpow_pos_of_pos (Nat.cast_pos.2 h) _

theorem half_le {k n : ℕ} (h : k ≤ n) : half k ≤ (n:ℝ) ^ ((k:ℝ)/2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [half]
  · exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 h) (by positivity)

theorem half_mono {k n : ℕ} (h : k ≤ n) : half k ≤ half n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.le_zero.1 h]
  · refine (half_le h).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_)
    have : (k:ℝ) ≤ n := Nat.cast_le.2 h
    linarith

theorem half_two (n : ℕ) : ((n:ℝ) + 1) * half n ≤ half (n+2) := by
  have h1 := half_le (show n ≤ n+2 by omega)
  have h2 : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
  calc ((n:ℝ) + 1) * half n ≤ ((n+2 : ℕ) : ℝ) * ((n+2 : ℕ) : ℝ) ^ ((n:ℝ)/2) := by
        refine mul_le_mul (by push_cast; linarith) h1 (half_pos n).le h2.le
    _ = half (n+2) := by
        rw [half, ← Real.rpow_one_add' h2.le (by positivity)]
        congr 1; push_cast; ring

variable {L : Type*} [DecidableEq L]

/-- The bound for a component of `k + 1` labels. -/
def share (A θ : ℝ) (k : ℕ) : ℝ := if k = 0 then A else if k = 1 then A ^ 2 else θ ^ (k+1)

/-- Large components are rare when their weight is small against the number of labels. -/
theorem component_count {c : Series L ℝ} {w : L → ℝ} {A θ : ℝ} {n₀ : ℕ} (hA : 1 ≤ A) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1/9) (hθn : n₀ * θ ≤ 1) (hw : ∀ i, 0 ≤ w i) {D : Finset L}
    (h : ∀ S ⊆ D, S.Nonempty → |c S| ≤ share A θ (#S - 1) * ∏ i ∈ S, w i) :
    ∀ B ⊆ D, #B ≤ n₀ → |expo c B| ≤ (3*A) ^ #B * half #B * ∏ i ∈ B, w i := by
  intro B
  induction B using Finset.strongInduction with
  | H B ih =>
    intro hBD hn
    rcases B.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp [half]
    obtain ⟨B, haB, rfl⟩ : ∃ B', a ∉ B' ∧ insert a B' = B :=
      ⟨B.erase a, notMem_erase _ _, insert_erase ha⟩
    have hA0 : 0 < 3*A := by linarith
    have hs (k : ℕ) : 0 ≤ share A θ k := by unfold share; split_ifs <;> positivity
    have hcard : #(insert a B) = #B + 1 := card_insert_of_notMem haB
    have hW : 0 ≤ ∏ i ∈ insert a B, w i := prod_nonneg fun i _ => hw i
    rw [expo_insert _ haB, Series.mul_apply]
    have h1 (S : Finset L) (hS : S ∈ B.powerset) :
        |slot a c S * expo c (B \ S)| ≤ share A θ #S * ((3*A) ^ (#B - #S) * half (#B - #S)) *
          ∏ i ∈ insert a B, w i := by
      have hS := mem_powerset.1 hS
      have haS : a ∉ S := fun k => haB (hS k)
      have k1 := h (insert a S) ((insert_subset_insert a hS).trans hBD) (insert_nonempty a S)
      rw [card_insert_of_notMem haS, Nat.add_sub_cancel] at k1
      have k2 := ih (B \ S) (lt_of_le_of_lt sdiff_subset (ssubset_insert haB))
        ((sdiff_subset.trans (subset_insert a B)).trans hBD)
        ((card_le_card (sdiff_subset.trans (subset_insert a B))).trans hn)
      rw [card_sdiff_of_subset hS] at k2
      rw [slot_apply _ haS, abs_mul]
      calc _ ≤ (share A θ #S * ∏ i ∈ insert a S, w i) *
            ((3*A) ^ (#B - #S) * half (#B - #S) * ∏ i ∈ B \ S, w i) :=
          mul_le_mul k1 k2 (abs_nonneg _) (mul_nonneg (hs _) (prod_nonneg fun i _ => hw i))
        _ = _ := by
          have e : (∏ i ∈ insert a S, w i) * ∏ i ∈ B \ S, w i = ∏ i ∈ insert a B, w i := by
            rw [prod_insert haS, prod_insert haB, mul_assoc, mul_comm (∏ i ∈ S, w i),
              prod_sdiff hS]
          rw [← e]; ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h1).trans ?_)
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hW
    rw [sum_powerset_apply_card fun k => share A θ k * ((3*A) ^ (#B - k) * half (#B - k)), hcard]
    have hn : #B + 1 ≤ n₀ := hcard ▸ hn
    clear hcard h1 hs
    generalize #B = n at hn ⊢
    have hG : 0 < (3*A) ^ (n+1) * half (n+1) := mul_pos (pow_pos hA0 _) (half_pos _)
    have hg (k : ℕ) (hk : k ≤ n) : (3*A) ^ (n-k) * half (n-k) ≤ (3*A) ^ (n+1) * half (n+1) :=
      mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega)) (half_mono (by omega))
        (half_pos _).le (pow_pos hA0 _).le
    have hpart (k : ℕ) (hk : k ∈ range (n+1)) :
        n.choose k • (share A θ k * ((3*A) ^ (n - k) * half (n - k))) ≤
          ((if k = 0 then 1/3 else 0) + (if k = 1 then 1/9 else 0) + n.choose k • θ ^ (k+1)) *
            ((3*A) ^ (n+1) * half (n+1)) := by
      have hk := Nat.lt_succ_iff.1 (mem_range.1 hk)
      have hr : 0 ≤ n.choose k • θ ^ (k+1) * ((3*A) ^ (n+1) * half (n+1)) :=
        mul_nonneg (nsmul_nonneg (by positivity) _) hG.le
      rcases k with _ | _ | k
      · simp only [share, ite_true, Nat.choose_zero_right, one_smul, zero_add, Nat.sub_zero] at hr ⊢
        have := half_mono (Nat.le_succ n)
        have e : A * ((3*A) ^ n * half n) = 1/3 * ((3*A) ^ (n+1) * half n) := by ring
        have e2 : 1/3 * ((3*A) ^ (n+1) * half n) ≤ 1/3 * ((3*A) ^ (n+1) * half (n+1)) := by gcongr
        rw [e]; simp only [zero_ne_one, ite_false, add_zero]; linarith
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
        simp only [zero_add, Nat.choose_one_right, nsmul_eq_mul, Nat.add_sub_cancel] at hr ⊢
        rw [show share A θ 1 = A ^ 2 by simp [share]]
        have h2 := half_two m
        have e : ((m+1 : ℕ) : ℝ) * (A ^ 2 * ((3*A) ^ m * half m)) =
            1/9 * ((3*A) ^ (m+1+1) * (((m:ℝ)+1) * half m)) := by push_cast; ring
        have e2 : 1/9 * ((3*A) ^ (m+1+1) * (((m:ℝ)+1) * half m)) ≤
            1/9 * ((3*A) ^ (m+1+1) * half (m+1+1)) := by gcongr
        rw [e]
        simp only [one_ne_zero, ite_false, ite_true, zero_add]
        rw [add_mul (1/9:ℝ)]
        exact e2.trans (le_add_of_nonneg_right hr)
      · rw [show share A θ (k+1+1) = θ ^ (k+1+1+1) by simp [share]]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, zero_add]
        rw [ite_eq_right (by omega), zero_add, smul_mul_assoc]
        exact nsmul_le_nsmul_right (mul_le_mul_of_nonneg_left (hg _ hk) (by positivity)) _
    refine (sum_le_sum hpart).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right ?_ hG.le).trans (one_mul _).le
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' (range (n+1)) 0, sum_ite_eq' (range (n+1)) 1]
    have h3 : ∑ k ∈ range (n+1), n.choose k • θ ^ (k+1) = θ * (θ + 1) ^ n := by
      rw [add_pow, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [nsmul_eq_mul, one_pow]; ring
    have h4 : (θ + 1) ^ n ≤ 3 := by
      calc (θ + 1) ^ n ≤ Real.exp θ ^ n := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp θ) n
        _ = Real.exp (n * θ) := by rw [← Real.exp_natCast_mul]
        _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.2 (le_trans ?_ hθn)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hθ
        _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h5 : θ * (θ + 1) ^ n ≤ 1/9 * 3 := mul_le_mul hθ1 h4 (by positivity) (by norm_num)
    rw [h3]
    split_ifs <;> linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
