module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra.Coefficient
import Mathlib.Tactic

/-! Removing a prescribed number of arrows converts a falling factorial
moment into the corresponding coefficient with two endpoint sources. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra

open Finset PhaseDiagram.XY
variable {A V : Type} [Fintype A] [Fintype V] [DecidableEq V]
  {e : A → V × V} {r : A → ℝ}

def factorialMoment (e : A → V × V) (r : A → ℝ) (a : A) (k : ℕ) : ℝ :=
  (r a) ^ k * coeff e r (k • jump (e a).swap) / coeff e r 0

theorem factorialMoment_zero (e : A → V × V) (hr : ∀ a, 0 ≤ r a) (a : A) :
    factorialMoment e r a 0 = 1 := by
  rw [factorialMoment, pow_zero, zero_smul, one_mul, div_self (coeff_pos e hr).ne']

theorem factorialMoment_nonneg (e : A → V × V) (hr : ∀ a, 0 ≤ r a) (a : A) (k : ℕ) :
    0 ≤ factorialMoment e r a k :=
  div_nonneg (mul_nonneg (pow_nonneg (hr _) _) (coeff_nonneg _ hr _)) (coeff_pos _ hr).le

variable [DecidableEq A]

theorem factorialMoment_succ (hr : ∀ a, 0 ≤ r a) {a : A} (ha : (e a).1 ≠ (e a).2) (k : ℕ) :
    factorialMoment e r a (k + 1) ≤ factorialMoment e r a k * factorialMoment e r a 1 := by
  cases k with
  | zero => rw [factorialMoment_zero e hr, one_mul]
  | succ n =>
    have hp := coeff_pos e hr
    have h := coeff_ratio e hr (Ne.symm ha) n
    unfold factorialMoment
    rw [one_smul, pow_one, div_mul_div_comm, div_le_div_iff₀ hp (mul_pos hp hp)]
    change r a ^ (n + 2) * coeff e r ((n + 2) • jump (e a).swap) * _ ≤ _
    refine le_trans (b := r a ^ (n + 2) * coeff e r 0 *
      (coeff e r ((n + 1) • jump (e a).swap) * coeff e r (jump (e a).swap))) ?_ (le_of_eq (by ring))
    refine le_trans (b := r a ^ (n + 2) * coeff e r 0 *
      (coeff e r ((n + 2) • jump (e a).swap) * coeff e r 0)) (le_of_eq (by ring)) ?_
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (pow_nonneg (hr _) _) hp.le)

theorem factorialMoment_le (hr : ∀ a, 0 ≤ r a) {a : A} (ha : (e a).1 ≠ (e a).2) (k : ℕ) :
    factorialMoment e r a k ≤ factorialMoment e r a 1 ^ k := by
  induction k with
  | zero => rw [pow_zero, factorialMoment_zero e hr]
  | succ k ih =>
    rw [pow_succ]
    exact (factorialMoment_succ hr ha k).trans
      (mul_le_mul_of_nonneg_right ih (factorialMoment_nonneg e hr a 1))

private theorem falling_one (m : A → ℕ) (a : A) (k : ℕ) :
    Current.falling m (Pi.single a k) = ((m a).descFactorial k : ℝ) := by
  rw [Current.falling, prod_eq_single_of_mem a (mem_univ _), Pi.single_eq_same]
  intro b _ hb
  simp [Pi.single_eq_of_ne hb]

private theorem ratePower_one (r : A → ℝ) (a : A) (k : ℕ) :
    Current.ratePower r (Pi.single a k) = r a ^ k := by
  rw [Current.ratePower, prod_eq_single_of_mem a (mem_univ _), Pi.single_eq_same]
  intro b _ hb
  simp [Pi.single_eq_of_ne hb]

theorem hasSum_factorialMoment (e : A → V × V) (hr : ∀ a, 0 ≤ r a) (a : A) (k : ℕ) :
    HasSum (fun m => value e r 0 m / coeff e r 0 * (m a).descFactorial k)
      (factorialMoment e r a k) := by
  let d := (Pi.single a k : A → ℕ)
  let g := fun m => m + d
  have hi : Function.Injective g := fun _ _ he => add_right_cancel he
  have hz (m) (hm : m ∉ Set.range g) :
      value e r 0 m / coeff e r 0 * (m a).descFactorial k = 0 := by
    have hd : ¬ d ≤ m := fun h => hm ⟨m - d, funext fun i => Nat.sub_add_cancel (h i)⟩
    rw [← falling_one, Current.falling_zero hd, mul_zero]
  refine (hi.hasSum_iff hz).mp ?_
  refine (((hasSum_coeff e hr (k • jump (e a).swap)).mul_left (r a ^ k)).div_const
    (coeff e r 0)).congr_fun fun m => ?_
  have he : jump (e a).swap = -jump (e a) := jump_swap (e a).1 (e a).2
  have hl := Current.lower_weight r m (Pi.single a k)
  rw [falling_one, ratePower_one] at hl
  simp only [Function.comp_apply, g, d, value, flux_add, flux_single, he, smul_neg,
    add_eq_zero_iff_eq_neg]
  split
  · rw [div_mul_eq_mul_div, mul_comm (Current.weight _ _), hl]
  · simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra
