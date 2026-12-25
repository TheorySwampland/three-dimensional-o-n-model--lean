module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Floor.Ring

/-! The sum of one row over a shifted lattice and the number of small
subfamilies, positive/rankgraph.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position

open Finset


/-- The weight of a row with the value `y`. -/
def weight (α R y : ℝ) : ℝ := if |y| ≤ R then (R / max 1 |y|) ^ α else 0

theorem weight_nonneg {α R y : ℝ} (hR : 1 ≤ R) : 0 ≤ weight α R y := by
  unfold weight
  split_ifs <;> positivity

theorem sum_rpow_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (n : ℕ) :
    ∑ j ∈ range n, ((j:ℝ)+1) ^ (-α) ≤ (n:ℝ) ^ (1-α) / (1-α) := by
  have hb : 0 < 1 - α := by linarith
  induction n with
  | zero => simp [Real.zero_rpow hb.ne']
  | succ n ih =>
    rw [sum_range_succ]
    have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
    have key : (n:ℝ) ^ (1-α) + (1-α) * ((n:ℝ)+1) ^ (-α) ≤ ((n:ℝ)+1) ^ (1-α) := by
      have hB := rpow_one_add_le_one_add_mul_self (s := -(1/((n:ℝ)+1))) (p := 1-α)
        (by rw [neg_le_neg_iff, div_le_one hn]; linarith [Nat.cast_nonneg (α := ℝ) n]) hb.le (by linarith)
      have he : (n:ℝ) = ((n:ℝ)+1) * (1 + -(1/((n:ℝ)+1))) := by field_simp; ring
      have hq : (0:ℝ) ≤ 1 + -(1/((n:ℝ)+1)) := by
        rw [← sub_eq_add_neg, sub_nonneg, div_le_one hn]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hp : ((n:ℝ)+1) ^ (-α) = ((n:ℝ)+1) ^ (1-α) * (1/((n:ℝ)+1)) := by
        rw [show -α = (1-α) - 1 by ring, Real.rpow_sub hn, Real.rpow_one]; ring
      rw [hp]
      conv_lhs => rw [show (n:ℝ) ^ (1-α) = (((n:ℝ)+1) * (1 + -(1/((n:ℝ)+1)))) ^ (1-α) by rw [← he]]
      rw [Real.mul_rpow hn.le hq]
      have := mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hn.le (1-α))
      linarith
    push_cast
    rw [le_div_iff₀ hb] at ih ⊢
    nlinarith

/-- The lattice points of one shifted row up to `R`. -/
def rowSet (c R : ℝ) : Finset ℤ := Icc ⌈-R - c⌉ ⌊R - c⌋

theorem mem_rowSet {c R : ℝ} {n : ℤ} : n ∈ rowSet c R ↔ |(n:ℝ) + c| ≤ R := by
  rw [rowSet, mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem sum_weight_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) {R : ℝ} (hR : 1 ≤ R) (c : ℝ) :
    ∑ n ∈ rowSet c R, weight α R (n + c) ≤ 2 * (1 + 1/(1-α)) * R := by
  have hb : 0 < 1 - α := by linarith
  have hR0 : 0 < R := by linarith
  let g : ℤ → ℕ := fun n => ⌊|(n:ℝ)+c|⌋₊
  let w : ℕ → ℝ := fun j => (R / max 1 (j:ℝ)) ^ α
  have hmaps : ∀ n ∈ rowSet c R, g n ∈ range (⌊R⌋₊ + 1) := fun n hn =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor (mem_rowSet.mp hn)))
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ j, #{n ∈ rowSet c R | g n = j} ≤ 2 := by
    intro j
    have hs : {n ∈ rowSet c R | g n = j} ⊆ {⌈(j:ℝ) - c⌉, ⌊-(j:ℝ) - c⌋} := by
      intro n hn
      have h := (Nat.floor_eq_iff (abs_nonneg ((n:ℝ)+c))).mp (mem_filter.mp hn).2
      have : n = ⌈(j:ℝ) - c⌉ ∨ n = ⌊-(j:ℝ) - c⌋ := by
        rcases le_total 0 ((n:ℝ)+c) with hp | hp
        · rw [abs_of_nonneg hp] at h
          exact Or.inl (Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
        · rw [abs_of_nonpos hp] at h
          exact Or.inr (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
      simpa only [mem_insert, mem_singleton] using this
    exact (card_le_card hs).trans card_le_two
  have hterm : ∀ j ∈ range (⌊R⌋₊+1), ∑ n ∈ rowSet c R with g n = j, weight α R (n+c) ≤ 2 * w j := by
    intro j _
    refine (sum_le_card_nsmul _ _ (w j) fun n hn => ?_).trans ?_
    · obtain ⟨hn, hj⟩ := mem_filter.mp hn
      have h := ((Nat.floor_eq_iff (abs_nonneg ((n:ℝ)+c))).mp hj).1
      rw [weight, ite_eq_left (mem_rowSet.mp hn)]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hR0.le (by positivity) (max_le_max le_rfl h)) h0
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib j) (by positivity)
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [sum_range_succ', add_comm, add_mul, one_mul]
  refine add_le_add ?_ ?_
  · simp only [w, Nat.cast_zero, max_eq_left zero_le_one, div_one]
    calc R ^ α ≤ R ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hR h1.le
      _ = R := Real.rpow_one R
  · have hw : ∀ j ∈ range ⌊R⌋₊, w (j+1) = R ^ α * ((j:ℝ)+1) ^ (-α) := by
      intro j _
      have : (0:ℝ) < (j:ℝ)+1 := by positivity
      simp only [w]
      push_cast
      rw [max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) j]), Real.div_rpow hR0.le this.le,
        Real.rpow_neg this.le, div_eq_mul_inv]
    rw [sum_congr rfl hw, ← mul_sum]
    calc R ^ α * ∑ j ∈ range ⌊R⌋₊, ((j:ℝ)+1) ^ (-α) ≤ R ^ α * (R ^ (1-α) / (1-α)) := by
          refine mul_le_mul_of_nonneg_left ((sum_rpow_le h0 h1 _).trans ?_) (by positivity)
          exact div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hR0.le) hb.le) hb.le
      _ = 1/(1-α) * R := by
          rw [← mul_div_assoc, ← Real.rpow_add hR0, add_sub_cancel, Real.rpow_one]; ring

/-- The number of subfamilies with at most `n` rows. -/
theorem card_small_le (m : Type) [Fintype m] [DecidableEq m] (n : ℕ) :
    #{S : Finset m | #S ≤ n} ≤ (1 + Fintype.card m) ^ n := by
  let F : (Fin n → Option m) → Finset m := fun f => univ.filter fun k => ∃ i, f i = some k
  have hsub : ({S : Finset m | #S ≤ n} : Finset (Finset m)) ⊆ univ.image F := by
    intro S hS
    have hS : #S ≤ n := (mem_filter.mp hS).2
    refine mem_image.mpr ⟨fun i => if h : i.val < #S then some (S.equivFin.symm ⟨i, h⟩).val else none,
      mem_univ _, ?_⟩
    ext k
    simp only [F, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with h
      exact Option.some_injective _ hi ▸ (S.equivFin.symm ⟨i, h⟩).2
    · intro hk
      refine ⟨⟨(S.equivFin ⟨k, hk⟩).val, (S.equivFin ⟨k, hk⟩).2.trans_le hS⟩, ?_⟩
      simp
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  simp [add_comm]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position
end
