module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Basic
public import Mathlib.Algebra.BigOperators.Expect

/-! Walsh coefficients of a finite table of signed answers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Walsh

open scoped BigOperators
open Finset
open Equator.Window.Ramp.Budget.Trial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product of the signs in the subtable. -/
def character (S : Finset ι) (a : ι → Bool) : ℝ :=
  ∏ i ∈ S, Relay.sign (a i)

/-- The coefficient with respect to independent fair signs. -/
def coefficient (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  𝔼 a, character S a * f a

/-- The counting density for a fixed choice of axes. -/
def density (x : ι → ℝ) (a : ι → Bool) : ℝ :=
  ∏ i, (1 + Relay.sign (a i) * x i) / 2

theorem density_expand (x : ι → ℝ) (a : ι → Bool) :
    density x a =
      (∑ S : Finset ι, character S a * ∏ i ∈ S, x i) /
        (Fintype.card (ι → Bool) : ℝ) := by
  unfold density
  rw [prod_div_distrib]
  congr 1
  · rw [show (∏ i, (1 + Relay.sign (a i) * x i)) =
        ∏ i, (Relay.sign (a i) * x i + 1) from prod_congr rfl fun _ _ => add_comm _ _]
    rw [Fintype.prod_add]
    simp [character, prod_mul_distrib]
  · simp [Fintype.card_pi]

theorem density_sum (x : ι → ℝ) : (∑ a, density x a) = 1 := by
  unfold density
  rw [← Fintype.prod_sum (fun i (b : Bool) => (1 + Relay.sign b * x i) / 2)]
  have h (i : ι) : (∑ b : Bool, (1 + Relay.sign b * x i) / 2) = 1 := by
    simp [Relay.sign]
    ring
  simp only [h, prod_const_one]

/-- Summing the kernel of the Walsh transform gives the diagonal kernel. -/
theorem character_sum (a b : ι → Bool) :
    (∑ S : Finset ι, character S a * character S b) =
      if a = b then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  have h :
      (∑ S : Finset ι, character S a * character S b) =
        ∏ i, (Relay.sign (a i) * Relay.sign (b i) + 1) := by
    rw [Fintype.prod_add]
    simp [character, prod_mul_distrib]
  rw [h]
  split_ifs with hab
  · subst b
    have hsign (i : ι) : Relay.sign (a i) * Relay.sign (a i) + 1 = 2 := by
      cases a i <;> norm_num [Relay.sign]
    simp [hsign, Fintype.card_pi]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      contrapose! hab
      exact funext hab
    apply prod_eq_zero (mem_univ i)
    cases h₁ : a i <;> cases h₂ : b i <;> simp_all [Relay.sign]

theorem parseval (f : (ι → Bool) → ℝ) :
    (∑ S : Finset ι, coefficient f S ^ 2) = 𝔼 a, f a ^ 2 := by
  classical
  calc
    _ = ∑ S : Finset ι, 𝔼 a, 𝔼 b,
        (character S a * character S b) * (f a * f b) := by
      refine sum_congr rfl fun S _ => ?_
      rw [coefficient, pow_two, Finset.expect_mul_expect]
      exact expect_congr rfl fun a _ => expect_congr rfl fun b _ => by ring
    _ = 𝔼 a, 𝔼 b, (∑ S : Finset ι, character S a * character S b) * (f a * f b) := by
      simp_rw [sum_mul, expect_sum_comm]
    _ = _ := by
      simp_rw [character_sum, expect_boole_mul]
      simp only [pow_two]

/-- Pay all nonconstant coefficients by the fairness penalty and the squared prices. -/
theorem young (u r : (ι → Bool) → ℝ) (B : Finset ι → ℝ)
    (hu : ∀ a, |u a| ≤ 6 * |r a|) :
    (∑ S ∈ (univ : Finset (Finset ι)).erase ∅, B S * |coefficient u S|) ≤
      (𝔼 a, r a ^ 2) + 9 * ∑ S ∈ (univ : Finset (Finset ι)).erase ∅, B S ^ 2 := by
  have hs : (∑ S ∈ (univ : Finset (Finset ι)).erase ∅, coefficient u S ^ 2) ≤
      36 * (𝔼 a, r a ^ 2) := by
    calc
      _ ≤ ∑ S : Finset ι, coefficient u S ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sq_nonneg _
      _ = 𝔼 a, u a ^ 2 := parseval u
      _ ≤ 𝔼 a, 36 * r a ^ 2 := by
        simp only [Fintype.expect_eq_sum_div_card]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact sum_le_sum fun a _ => by
          have ha := mul_self_le_mul_self (abs_nonneg _) (hu a)
          simpa only [mul_assoc, ← pow_two, sq_abs, mul_pow, show (6 : ℝ) ^ 2 = 36 by norm_num]
            using ha
      _ = _ := (mul_expect _ _ _).symm
  calc
    _ ≤ ∑ S ∈ (univ : Finset (Finset ι)).erase ∅,
        (coefficient u S ^ 2 / 36 + 9 * B S ^ 2) := by
      refine sum_le_sum fun S _ => ?_
      nlinarith only [sq_nonneg (|coefficient u S| / 6 - 3 * B S), sq_abs (coefficient u S)]
    _ = (∑ S ∈ (univ : Finset (Finset ι)).erase ∅, coefficient u S ^ 2) / 36 +
        9 * ∑ S ∈ (univ : Finset (Finset ι)).erase ∅, B S ^ 2 := by
      rw [sum_add_distrib, sum_div, mul_sum]
    _ ≤ _ := by linarith only [hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Walsh
end
