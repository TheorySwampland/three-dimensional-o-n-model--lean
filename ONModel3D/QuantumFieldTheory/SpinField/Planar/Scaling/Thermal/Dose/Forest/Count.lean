module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Forest
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp

/-! Counting the forests in `crossover/cumulant.md` (7). For a fixed
root set with m elements there are at most N^(N-m) parent maps, including
maps that fail the ordering test. The exponential series absorbs N^N/n!
when the two magnetic slots do not have a factorial of their own. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest

open Exclusion (majorant)

variable {a D : ℝ} {K N m : ℕ}

/-- Use N+1 to allow a harmless extra unit in the volume estimates. -/
def size (N : ℕ) : ℝ := 1 + (N : ℝ)

theorem one_le_size (N : ℕ) : 1 ≤ size N := le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem size_pos (N : ℕ) : 0 < size N := zero_lt_one.trans_le (one_le_size N)

def gain (a : ℝ) (K : ℕ) : ℝ := (1 - a/3) / K

theorem gain_pos (ha : a < 3) (hK : 0 < K) : 0 < gain a K :=
  div_pos (by linarith) (Nat.cast_pos.mpr hK)

/-- The cardinality gain of the roots pays the factor in (6).
The lower bound on m is supplied before summing over root sets. -/
theorem parent_bound (ha : a < 3) (hK : 0 < K) (hm : m ≤ N) (hN : N ≤ K*m) :
    (N : ℝ) ^ (N-m) * (size N ^ (a/3)) ^ m ≤
      size N ^ N * size N ^ (-(gain a K * N)) := by
  have hb := size_pos N
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have he : gain a K * N ≤ (1-a/3) * m := by
    refine (mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ K * (m : ℝ) by exact_mod_cast hN)
      (gain_pos ha hK).le).trans_eq ?_
    rw [← mul_assoc, gain,div_mul_cancel₀ _ hK'.ne']
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg N)
    (show (N : ℝ) ≤ size N from le_add_of_nonneg_left zero_le_one) _) (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast hb.le, ← Real.rpow_natCast (size N) (N-m),
    ← Real.rpow_natCast (size N) N, ← Real.rpow_add hb, ← Real.rpow_add hb, Nat.cast_sub hm]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_size _) (by linarith)

def constant (D : ℝ) : ℝ := ((1 + D) * (4 * Real.exp 1)) ^ 3

theorem constant_pos (hD : 0 ≤ D) : 0 < constant D := by unfold constant; positivity

private theorem extra_pair (n : ℕ) :
    size (n+2) ^ (n+2) / (n.factorial : ℝ) ≤ (4 * Real.exp 1) ^ (n+3) := by
  have he : size (n+2) = ((n+3 : ℕ) : ℝ) := by unfold size; push_cast; ring
  have hb := size_pos (n+2)
  have hf : size (n+2) ^ n / (n.factorial : ℝ) ≤ Real.exp 1 ^ (n+3) := by
    refine (Real.pow_div_factorial_le_exp _ hb.le n).trans_eq ?_
    rw [he,← Real.exp_natCast_mul,mul_one]
  have hx : size (n+2) ≤ (2:ℝ)^(n+3) := by
    rw [he]
    exact_mod_cast (Nat.lt_two_pow_self (n := n+3)).le
  have hx' := pow_le_pow_left₀ hb.le hx 2
  rw [pow_right_comm,show (2:ℝ)^2 = 4 by norm_num] at hx'
  rw [pow_add, mul_comm, mul_div_assoc,mul_pow]
  exact mul_le_mul hx' hf (by positivity) (by positivity)

/-- Sum of estimates in the units of the thermal Taylor coefficients. -/
theorem factorial_bound (hD : 0 ≤ D) (ha : a < 3) (hK : 0 < K) (n : ℕ) :
    D^(n+2) * (size (n+2) ^ (n+2) * size (n+2) ^ (-(gain a K * (n+2:ℕ)))) /
      (n.factorial : ℝ) ≤ majorant (constant D) (gain a K) n := by
  have h₀ := size_pos (n+2)
  have h₁ : 1 ≤ 4 * Real.exp 1 := one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_exp_iff.mpr zero_le_one)
  have h₂ : 1 ≤ 1 + D := le_add_of_nonneg_right hD
  have h₃ : D^(n+2) * (size (n+2) ^ (n+2) / (n.factorial : ℝ)) ≤
      constant D ^ (n+1) := by
    rw [constant, ← pow_mul,mul_pow]
    exact mul_le_mul ((pow_le_pow_left₀ hD (by linarith : D ≤ 1+D) _).trans
      (pow_le_pow_right₀ h₂ (by omega))) ((extra_pair n).trans
        (pow_le_pow_right₀ h₁ (by omega))) (by positivity) (by positivity)
  have hg := gain_pos ha hK
  have h₄ : size (n+2) ^ (-(gain a K * (n+2:ℕ))) ≤ (1 + (n:ℝ)) ^ (-(gain a K * n)) := by
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_size _) (neg_le_neg
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right n 2)) hg.le))).trans ?_
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add_right (Nat.cast_le.mpr (Nat.le_add_right n 2)) 1) (by simp only [neg_nonpos]; positivity)
  rw [majorant, ← mul_assoc, mul_div_right_comm, mul_div_assoc]
  exact mul_le_mul h₃ h₄ (by positivity) (pow_nonneg (constant_pos hD).le _)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A forest is specified by its roots and one earlier parent for
each remaining label. A compatible order is used only as a witness. -/
def Ordered (s : Finset I) (p : ↥(sᶜ) → I) : Prop :=
  ∃ rank : I → ℕ, Function.Injective rank ∧ ∀ i, rank (p i) < rank i.val

open scoped Classical in
def parents (s : Finset I) := Finset.univ.filter (Ordered s)

def roots (I : Type) [Fintype I] (K : ℕ) :=
  (Finset.univ : Finset I).powerset.filter fun s => Fintype.card I ≤ K * s.card

theorem sum_bound (ha : a < 3) (hK : 0 < K) (hD : 0 ≤ D)
    {F : (s : Finset I) → (↥(sᶜ) → I) → ℝ}
    (h : ∀ s ∈ roots I K, ∀ p ∈ parents s,
      F s p ≤ D ^ Fintype.card I * (size (Fintype.card I) ^ (a/3)) ^ s.card) :
    let N := Fintype.card I
    (∑ s ∈ roots I K, ∑ p ∈ parents s, F s p) ≤
      (2 * D)^N * (size N ^ N * size N ^ (-(gain a K * N))) := by
  intro N
  have hb := size_pos N
  let B := size N ^ N * size N ^ (-(gain a K * N))
  have hB : 0 ≤ B := by unfold B; positivity
  have hroot : ((roots I K).card : ℝ) ≤ (2 : ℝ)^N := by
    have hsub : roots I K ⊆ (Finset.univ : Finset I).powerset := Finset.filter_subset _ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_powerset,Finset.card_univ] at hc
    exact_mod_cast hc
  have step (s : Finset I) (hs : s ∈ roots I K) :
      ∑ p ∈ parents s, F s p ≤ D ^ N * B := by
    have hp : ((parents s).card : ℝ) ≤ (N : ℝ)^(N-s.card) := by
      have hc := Finset.card_le_univ (parents s)
      rw [Fintype.card_fun, Fintype.card_coe,Finset.card_compl] at hc
      exact_mod_cast hc
    have hr : (N : ℝ)^(N-s.card) * (size N ^ (a/3)) ^ s.card ≤ B :=
      parent_bound ha hK (Finset.card_le_univ _) (Finset.mem_filter.mp hs).2
    refine (Finset.sum_le_card_nsmul _ _ _ (h s hs)).trans ?_
    rw [nsmul_eq_mul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hD _)
    exact (mul_le_mul_of_nonneg_right hp (by positivity)).trans hr
  refine (Finset.sum_le_card_nsmul _ _ _ step).trans ?_
  rw [nsmul_eq_mul,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_right hroot (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest
end
