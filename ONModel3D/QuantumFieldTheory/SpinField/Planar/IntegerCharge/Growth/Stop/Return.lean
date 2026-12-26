module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Barrier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Repeat visits to the stopping vertex

For the deep part of the estimate in large-charge/foldcharge.md, bound
the cost of testing every arrival by a constant times a single visit.
In the comparison function the marked vertex has its full radius.
Until arrival its radius is untouched by the recurrence. At arrival
the exponential weight pays for the integral over possible return times.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop

open NonGaussian Bridge Bridge.Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  (b : I) {K M : ℝ} {q : I → ℝ}

namespace Return

/-- Keep the marked radius at one inside the source. The weight alone
depends on its remaining time, including at zero. -/
def value (K : ℝ) (x a : I) (q : I → ℝ) : ℝ :=
  2 * Real.exp (K * q x) * pairSource g (Function.update q x 1) a b x

theorem continuous_value (K : ℝ) (x a : I) : Continuous (value g b K x a) :=
  (continuous_const.mul (continuous_const.mul (continuous_apply x)).rexp).mul
    ((continuous_pairSource g a b x).comp (continuous_id.update x continuous_const))

theorem nonneg (K : ℝ) (x a : I) (hq : 0 ≤ q) : 0 ≤ value g b K x a q :=
  mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le)
    (pairSource_nonneg g (update_nonneg hq x zero_le_one) a b x)

private theorem before (K : ℝ) (x a : I) (ha : a ≠ x) (hq : 0 ≤ q) :
    (∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a, value g b K x j (Function.update q a t)) =
      value g b K x a q := by
  unfold value
  simp only [Function.update_of_ne ha.symm, Function.update_comm ha,
    intervalIntegral.integral_const_mul]
  rw [pairSource_before_visit g (update_nonneg hq x zero_le_one) a b x ha,
    Function.update_of_ne ha, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- The continuation from any next vertex costs at most the ordinary
source out of the marked vertex. -/
private theorem continuation (x j : I) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    pairSource g q j b x ≤ source g q x b := by
  have hj : response g q j x ≤ 1 := by
    refine (response_le g q j x).trans ?_
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (h1 j))).trans
      (Real.sqrt_le_one.mpr (h1 x))
  have hp := (pairResponse_le_product g hq j b x).trans
    (mul_le_of_le_one_left (response_nonneg g q x b) hj)
  rw [pairResponse] at hp
  rw [source_eq, mul_comm (vacuum g q)]
  exact (div_le_iff₀ (vacuum_pos g q)).mp hp

private theorem weight {s m : ℝ} (hs : 0 ≤ s) (hm : 2 * m ≤ K) :
    1 + m * (2 * ∫ t in (0 : ℝ)..s, Real.exp (K * t)) ≤ 2 * Real.exp (K * s) := by
  have hi : 0 ≤ ∫ t in (0 : ℝ)..s, Real.exp (K * t) :=
    intervalIntegral.integral_nonneg hs fun _ _ => (Real.exp_pos _).le
  have he := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := s) (f := Real.exp) K
  rw [mul_zero, integral_exp, Real.exp_zero] at he
  linarith only [he, mul_le_mul_of_nonneg_right hm hi, Real.exp_pos (K * s)]

private theorem arrival (x : I) (hK : 2 * ∑ j, g.jump x j ≤ K) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    source g q x b +
      (∑ j, g.jump x j * ∫ t in (0 : ℝ)..q x, value g b K x j (Function.update q x t)) ≤
      value g b K x x q := by
  let r := Function.update q x 1
  have hr : 0 ≤ r := update_nonneg hq x zero_le_one
  have hr' : q ≤ r ∧ r ≤ 1 := by
    constructor <;> intro i <;> by_cases hi : i = x
    · rw [hi, show r x = 1 from Function.update_self ..]; exact h1 x
    · exact (Function.update_of_ne hi _ _).symm.le
    · rw [hi, show r x = 1 from Function.update_self ..]; exact le_rfl
    · rw [show r i = q i from Function.update_of_ne hi _ _]; exact h1 i
  let A := 2 * ∫ t in (0 : ℝ)..q x, Real.exp (K * t)
  have hA : 0 ≤ A := mul_nonneg zero_le_two
    (intervalIntegral.integral_nonneg (show 0 ≤ q x from hq x) fun _ _ => (Real.exp_pos _).le)
  have hu (j : I) :
      (∫ t in (0 : ℝ)..q x, value g b K x j (Function.update q x t)) ≤ A * source g r x b := by
    simp only [value, Function.update_self, Function.update_idem]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (continuation g b x j hr hr'.2) hA
  calc
    _ ≤ source g r x b + ∑ j, g.jump x j * (A * source g r x b) :=
      add_le_add (source_mono g hr'.1 x b)
        (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu j) (g.jump_nonneg _ _))
    _ = (1 + (∑ j, g.jump x j) * A) * source g r x b := by
      rw [← Finset.sum_mul, add_mul, one_mul, mul_assoc _ A (source g r x b)]
    _ ≤ 2 * Real.exp (K * q x) * source g r x b :=
      mul_le_mul_of_nonneg_right (weight (hq x) hK) (source_nonneg g r x b)
    _ = _ := by rw [value, pairSource_at_start, Function.update_self, one_mul]

theorem step (hK : ∀ x, 2 * ∑ j, g.jump x j ≤ K) (x a : I) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    (if a = x then source g q a b else 0) +
      (∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a, value g b K x j (Function.update q a t)) ≤
      value g b K x a q := by
  by_cases ha : a = x
  · subst a
    rw [ite_eq_left rfl]
    exact arrival g b x (hK x) hq h1
  rw [ite_eq_right ha, zero_add, before g b K x a ha hq]

end Return

/-- A uniform bound on the total outgoing rate suffices, independently of
the size of the graph or the separation of the ordinary endpoints. -/
def barrier (g : Bridge.Graph I E) (b : I) {M : ℝ} (hM : ∀ a, ∑ j, g.jump a j ≤ M) :
    Barrier g b (2 * Real.exp (2 * (M + 1)^2)) where
  V := Return.value g b (2 * (M + 1)^2)
  continuous := Return.continuous_value g b _
  nonneg x a _ hq _ := Return.nonneg g b _ x a hq
  step x a _ hq h1 := Return.step g b
    (fun i => by nlinarith only [hM i, sq_nonneg (M + 1/2)]) x a hq h1
  top x a := by
    simp only [Return.value, Pi.one_apply, mul_one]
    rw [show Function.update (1 : I → ℝ) x 1 = 1 from Function.update_eq_self x _]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop
end
