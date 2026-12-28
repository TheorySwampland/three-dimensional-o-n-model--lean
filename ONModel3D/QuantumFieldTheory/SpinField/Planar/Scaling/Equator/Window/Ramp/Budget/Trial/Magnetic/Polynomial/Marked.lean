module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Polynomial.Wick
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A fixed trial leg in the coefficient energy -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs

open FixedCenter.Large.Wick (matching matching_empty)

def marked (a : ℝ) (v : Tag → ℝ) (w : Finset Tag → ℝ) (S : Finset Tag) : ℝ :=
  a * w S + ∑ i ∈ S, v i * w (S.erase i)

theorem marked_square (a : ℝ) (v : Tag → ℝ) (w : Finset Tag → ℝ) (S : Finset Tag) :
    centered (marked a v w) S ^ 2 ≤
      2 * a ^ 2 * centered w S ^ 2 + 2 * 2 ^ S.card * singlePart v w S := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h,centered,singlePart]
  let t := ∑ i ∈ S, v i * w (S.erase i)
  have ht : t ^ 2 ≤ S.card * singlePart v w S := by
    simpa only [singlePart,mul_pow] using
      (sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => v i * w (S.erase i)))
  have hn : (S.card : ℝ) ≤ 2 ^ S.card := by exact_mod_cast (Nat.lt_two_pow_self (n := S.card)).le
  have hp : 0 ≤ singlePart v w S :=
    sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hx := ht.trans (mul_le_mul_of_nonneg_right hn hp)
  simp only [centered,ite_eq_right h.ne_empty,marked]
  change (a * w S + t) ^ 2 ≤ _
  nlinarith [sq_nonneg (a * w S - t)]

theorem marked_energy (A : Finset Tag) {c : ℝ} (hc : 0 ≤ c)
    (a : ℝ) (v : Tag → ℝ) (w : Finset Tag → ℝ) :
    energy A c (centered (marked a v w)) ≤
      2 * a ^ 2 * energy A c (centered w) +
        4 * c * (∑ i ∈ A, v i ^ 2) * energy A (2*c) w := by
  have h : (∑ S ∈ A.powerset, c ^ S.card * centered (marked a v w) S ^ 2) ≤
      ∑ S ∈ A.powerset, (2 * a ^ 2 * (c ^ S.card * centered w S ^ 2) +
        2 * ((2*c) ^ S.card * singlePart v w S)) := by
    refine sum_le_sum fun S _ => ?_
    apply le_trans (mul_le_mul_of_nonneg_left (marked_square a v w S) (pow_nonneg hc _))
    rw [mul_pow]
    exact le_of_eq (by ring)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  refine h.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (single_sum_le A (mul_nonneg (by norm_num) hc) v w)
    (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq (by ring))

theorem marked_le (A : Finset Tag) {c : ℝ} (hc : 0 ≤ c)
    (m : Tag → ℝ) {B : Tag → Tag → ℝ} (hB : ∀ i j, B i j = B j i)
    (ht : interaction A c m B ≤ 1 / 2) (ht' : interaction A (2*c) m B ≤ 1 / 2)
    (a : ℝ) (v : Tag → ℝ) :
    energy A c (centered (marked a v (matching m B))) ≤
      4 * a ^ 2 * interaction A c m B + 8 * c * (∑ i ∈ A, v i ^ 2) := by
  have hp : energy A (2*c) (matching m B) ≤ 2 := by
    rw [energy_centered,matching_empty,one_pow]
    linarith [centered_le A (by positivity) m hB ht']
  apply (marked_energy A hc a v (matching m B)).trans
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (centered_le A hc m hB ht)
      (by positivity : 0 ≤ 2 * a ^ 2)).trans (le_of_eq (by ring))
  · exact (mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ 4 * c * ∑ i ∈ A, v i ^ 2)).trans (le_of_eq (by ring))

end Signs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
