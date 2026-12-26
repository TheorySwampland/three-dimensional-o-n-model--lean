module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Count.Local
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing.Basic

/-! The whole exponential moment follows by summing over subsets of active terminals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Count

open Finset PhaseDiagram
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {m : ℕ}
  {k : Side E → ℝ} {c : Chain.Step E m → ℝ} {B L K : ℝ}

def loss (E : Type) [Fintype E] (B L : ℝ) :=
  Fintype.card (Side E) * Real.exp (-(L * B / 192))

def test (B L : ℝ) (n : Flow (Side E)) := ∏ i, (1 + term B L n i)

def high (B : ℝ) (n : Flow (Side E)) :=
  ∑ i : Side E, if B / 48 < Crossing.count {i} n then Crossing.count {i} n else 0

theorem high_le (hL : 0 < L) (B : ℝ) (n : Flow (Side E)) :
    Real.exp (L / 2 * high B n) ≤ test B L n := by
  rw [high, mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
  rw [Crossing.count_singleton, term]
  split
  next h =>
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [Real.exp_le_exp]
    linarith only [mul_lt_mul_of_pos_left h hL]
  rw [mul_zero, Real.exp_zero]
  exact le_add_of_nonneg_right (Real.exp_pos _).le

theorem moment (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c)
    (hL : 0 < L) (hr : ∀ i, k i ≤ K) (hK : K * Real.exp L ≤ L * B / 192) :
    ∃ A : ℝ, HasSum (fun n => Chain.law u v k c 0 n * test B L n) A ∧
      A ≤ Real.exp (loss E B L) := by
  choose a ha hle using local_moment u v hk hc hL hr hK
  refine ⟨_, (hasSum_sum (s := univ.powerset) fun i _ => ha i).congr_fun
    (fun n => by rw [test, prod_one_add, mul_sum]), ?_⟩
  refine (sum_le_sum (fun i _ => hle i)).trans ?_
  rw [← prod_one_add, loss, ← card_univ, ← nsmul_eq_mul, ← sum_const, Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => add_nonneg zero_le_one (Real.exp_pos _).le) fun _ _ => ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Count
end
