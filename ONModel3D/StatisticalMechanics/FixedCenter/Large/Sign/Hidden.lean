module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Flip
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Averages over the signs of a real vector with a nonnegative quadratic exponent.
All moments are nonnegative, uniform-phase-diagram/center/sign.md, lines 14–18
and 40–52. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open Finset

variable {I : Type} [Fintype I]

/-- The hidden exponent of a symmetric table. -/
def energy (A : I → I → ℝ) (y : I → ℝ) : ℝ := (∑ i, ∑ j, A i j * (y i * y j)) / 2

/-- The weighted sum of the hidden coordinates. -/
def load (c y : I → ℝ) : ℝ := ∑ k, c k * y k

/-- Change the signs of a vector. -/
def switch (ε : I → ℤˣ) (y : I → ℝ) : I → ℝ := fun i => unit (ε i) * y i

theorem continuous_energy (A : I → I → ℝ) : Continuous (energy A) := by
  unfold energy
  fun_prop

theorem continuous_load (c : I → ℝ) : Continuous (load c) := by
  unfold load
  fun_prop

omit [Fintype I] in
theorem continuous_switch (ε : I → ℤˣ) : Continuous (switch ε) := by
  unfold switch
  fun_prop

variable [DecidableEq I]

/-- The average over the signs of a vector. -/
def spread (F : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  (Fintype.card (I → ℤˣ) : ℝ)⁻¹ * ∑ ε : I → ℤˣ, F (switch ε x)

theorem continuous_spread {F : (I → ℝ) → ℝ} (hF : Continuous F) : Continuous (spread F) :=
  continuous_const.mul (continuous_finsetSum _ fun ε _ => hF.comp (continuous_switch ε))

theorem spread_nonneg {F : (I → ℝ) → ℝ} {x : I → ℝ} (h : ∀ ε, 0 ≤ F (switch ε x)) :
    0 ≤ spread F x :=
  mul_nonneg (inv_nonneg.mpr card_pos.le) (sum_nonneg fun ε _ => h ε)

theorem spread_pos {F : (I → ℝ) → ℝ} {x : I → ℝ} (h : ∀ ε, 0 < F (switch ε x)) :
    0 < spread F x :=
  mul_pos (inv_pos.mpr card_pos) (sum_pos (fun ε _ => h ε) univ_nonempty)

theorem spread_add (F G : (I → ℝ) → ℝ) (x : I → ℝ) :
    spread (fun y => F y + G y) x = spread F x + spread G x := by
  simp only [spread, sum_add_distrib, mul_add]

theorem spread_const_mul (r : ℝ) (F : (I → ℝ) → ℝ) (x : I → ℝ) :
    spread (fun y => r * F y) x = r * spread F x := by
  simp only [spread, ← mul_sum]
  ring

theorem spread_sum {κ : Type*} (s : Finset κ) (F : κ → (I → ℝ) → ℝ) (x : I → ℝ) :
    spread (fun y => ∑ k ∈ s, F k y) x = ∑ k ∈ s, spread (F k) x := by
  simp only [spread, ← mul_sum]
  rw [sum_comm]

theorem spread_mono {F G : (I → ℝ) → ℝ} {x : I → ℝ} (h : ∀ ε, F (switch ε x) ≤ G (switch ε x)) :
    spread F x ≤ spread G x :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun ε _ => h ε) (inv_nonneg.mpr card_pos.le)

/-- The average of a monomial. -/
theorem spread_monomial_nonneg (n : I → ℕ) (x : I → ℝ) : 0 ≤ spread (fun y => ∏ i, y i ^ n i) x := by
  refine mul_nonneg (inv_nonneg.mpr card_pos.le) ?_
  have h := prod_univ_sum (fun _ : I => (univ : Finset ℤˣ)) fun i t => (unit t * x i) ^ n i
  rw [Fintype.piFinset_univ] at h
  change 0 ≤ ∑ ε : I → ℤˣ, ∏ i, (unit (ε i) * x i) ^ n i
  rw [← h]
  refine prod_nonneg fun i _ => ?_
  have hu : (univ : Finset ℤˣ) = {1, -1} := by decide
  rw [hu, sum_pair (by decide)]
  have h1 : unit (-1) = -1 := by simp [unit]
  rw [unit_one, h1, one_mul, neg_one_mul]
  rcases Nat.even_or_odd (n i) with he | ho
  · rw [he.neg_pow]
    exact add_nonneg (he.pow_nonneg _) (he.pow_nonneg _)
  · rw [ho.neg_pow, add_neg_cancel]

/-- All moments of `F` are nonnegative at `x`. -/
def Positive (x : I → ℝ) (F : (I → ℝ) → ℝ) : Prop :=
  ∀ n : I → ℕ, 0 ≤ spread (fun y => (∏ i, y i ^ n i) * F y) x

namespace Positive

variable {x : I → ℝ} {F G : (I → ℝ) → ℝ}

theorem one : Positive x fun _ => 1 := fun n => by
  simpa only [mul_one] using spread_monomial_nonneg n x

theorem coord (hF : Positive x F) (i : I) : Positive x fun y => y i * F y := fun n => by
  refine (hF (n + Pi.single i 1)).trans_eq (congrArg (fun G => spread G x) (funext fun y => ?_))
  have h : ∏ k, y k ^ (n + Pi.single i 1 : I → ℕ) k = (∏ k, y k ^ n k) * y i := by
    simp only [Pi.add_apply, pow_add, prod_mul_distrib]
    congr 1
    rw [prod_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, pow_zero])
      (fun h => (h (mem_univ i)).elim), Pi.single_eq_same, pow_one]
  rw [h, mul_assoc]

theorem add (hF : Positive x F) (hG : Positive x G) : Positive x fun y => F y + G y := fun n => by
  simp only [mul_add, spread_add]
  exact add_nonneg (hF n) (hG n)

theorem const_mul (hF : Positive x F) {r : ℝ} (hr : 0 ≤ r) : Positive x fun y => r * F y :=
  fun n => by
    simp only [mul_left_comm _ r, spread_const_mul]
    exact mul_nonneg hr (hF n)

theorem sum {κ : Type*} (s : Finset κ) {F : κ → (I → ℝ) → ℝ} (h : ∀ k ∈ s, Positive x (F k)) :
    Positive x fun y => ∑ k ∈ s, F k y := fun n => by
  simp only [mul_sum, spread_sum]
  exact sum_nonneg fun k hk => h k hk n

theorem nonneg (hF : Positive x F) : 0 ≤ spread F x := by
  simpa using hF 0

theorem energy_mul {A : I → I → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hF : Positive x F) :
    Positive x fun y => energy A y * F y := by
  have h : (fun y => energy A y * F y) = fun y => ∑ i, ∑ j, A i j / 2 * (y i * (y j * F y)) := by
    funext y
    simp only [energy, sum_div, sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h]
  exact sum _ fun i _ => sum _ fun j _ =>
    ((hF.coord j).coord i).const_mul (div_nonneg (hA i j) two_pos.le)

theorem exp_energy {A : I → I → ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    Positive x fun y => Real.exp (energy A y) := by
  have hp (D : ℕ) : Positive x fun y => energy A y ^ D := by
    induction D with
    | zero => simpa only [pow_zero] using (one : Positive x fun _ => 1)
    | succ D ih => simpa only [pow_succ'] using ih.energy_mul hA
  intro n
  have hs : HasSum (fun D : ℕ => spread (fun y => (∏ i, y i ^ n i) *
      ((D.factorial : ℝ)⁻¹ * energy A y ^ D)) x)
        (spread (fun y => (∏ i, y i ^ n i) * Real.exp (energy A y)) x) := by
    refine (hasSum_sum fun ε _ => ?_).mul_left _
    refine HasSum.mul_left _ ?_
    have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (energy A (switch ε x))
    rw [← Real.exp_eq_exp_ℝ] at this
    exact this
  exact hs.nonneg fun D => (hp D).const_mul (by positivity) n

end Positive

/-- The averaged hidden weight. -/
def mass (A : I → I → ℝ) (x : I → ℝ) : ℝ := spread (fun y => Real.exp (energy A y)) x

/-- The averaged pair, before division by the averaged weight. -/
def second (A : I → I → ℝ) (i j : I) (x : I → ℝ) : ℝ :=
  spread (fun y => y i * (y j * Real.exp (energy A y))) x

/-- The averaged weighted sum of pairs. -/
def first (A : I → I → ℝ) (c : I → ℝ) (i : I) (x : I → ℝ) : ℝ := ∑ j, c j * second A i j x

variable {A : I → I → ℝ} {c : I → ℝ}

theorem mass_pos (x : I → ℝ) : 0 < mass A x := spread_pos fun _ => Real.exp_pos _

theorem continuous_mass : Continuous (mass A) := continuous_spread (continuous_energy A).rexp

theorem continuous_second (i j : I) : Continuous (second A i j) :=
  continuous_spread ((continuous_apply i).mul ((continuous_apply j).mul (continuous_energy A).rexp))

theorem continuous_first (i : I) : Continuous (first A c i) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_second i j)

theorem second_nonneg (hA : ∀ i j, 0 ≤ A i j) (i j : I) (x : I → ℝ) : 0 ≤ second A i j x :=
  (((Positive.exp_energy hA).coord j).coord i).nonneg

theorem second_comm (i j : I) (x : I → ℝ) : second A i j x = second A j i x := by
  simp only [second, mul_left_comm]

theorem second_self (i : I) (x : I → ℝ) : second A i i x = x i ^ 2 * mass A x := by
  rw [mass, ← spread_const_mul, second]
  simp only [spread]
  congr 1
  refine sum_congr rfl fun ε _ => ?_
  rw [← mul_assoc, ← sq, switch, mul_pow, unit_sq, one_mul]

theorem first_nonneg (hA : ∀ i j, 0 ≤ A i j) (hc : ∀ i, 0 ≤ c i) (i : I) (x : I → ℝ) :
    0 ≤ first A c i x := sum_nonneg fun j _ => mul_nonneg (hc j) (second_nonneg hA i j x)

theorem first_ge (hA : ∀ i j, 0 ≤ A i j) (hc : ∀ i, 0 ≤ c i) (i : I) (x : I → ℝ) :
    c i * (x i ^ 2 * mass A x) ≤ first A c i x := by
  rw [← second_self]
  exact single_le_sum (f := fun j => c j * second A i j x)
    (fun j _ => mul_nonneg (hc j) (second_nonneg hA i j x)) (mem_univ i)

theorem first_eq (i : I) (x : I → ℝ) :
    first A c i x = spread (fun y => y i * (load c y * Real.exp (energy A y))) x := by
  simp only [first, second, ← spread_const_mul]
  rw [← spread_sum]
  refine congrArg (fun G => spread G x) (funext fun y => ?_)
  rw [load, sum_mul, mul_sum]
  exact sum_congr rfl fun j _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
