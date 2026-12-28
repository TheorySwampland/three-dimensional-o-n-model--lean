module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Polynomial.Erase
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Matching
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith

/-! # Matching coefficients for distinct windows

Resolve every vertex in turn. For a set of `n` vertices, the row
has precisely `n` terms, including its singleton. Summing the row
Cauchy bounds cancels that factor against the number of available rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs

open FixedCenter.Large.Wick (matching matching_eq matching_empty)

variable {m : Tag → ℝ} {B : Tag → Tag → ℝ} {S : Finset Tag}

theorem row_square (m : Tag → ℝ) (hB : ∀ i j, B i j = B j i) {i : Tag} (hi : i ∈ S) :
    matching m B S ^ 2 ≤ S.card *
      (m i ^ 2 * matching m B (S.erase i) ^ 2 + singlePart (B i) (matching m B) (S.erase i)) := by
  let f := fun j => if j = i then m i * matching m B (S.erase i)
    else B i j * matching m B ((S.erase i).erase j)
  have hf (j) (hj : j ∈ S.erase i) : f j = B i j * matching m B ((S.erase i).erase j) :=
    ite_eq_right (ne_of_mem_erase hj)
  have hm : (∑ j ∈ S, f j) = matching m B S := by
    rw [← add_sum_erase _ _ hi,matching_eq hB hi,sum_congr rfl hf]
    simp only [f,ite_true]
  have hs : (∑ j ∈ S, f j ^ 2) = m i ^ 2 * matching m B (S.erase i) ^ 2 +
      singlePart (B i) (matching m B) (S.erase i) := by
    rw [← add_sum_erase _ _ hi,show f i = m i * matching m B (S.erase i) from ite_eq_left rfl,
      mul_pow,singlePart]
    exact congrArg (_ + ·) (sum_congr rfl fun j hj => by rw [hf j hj,mul_pow])
  rw [← hs,← hm]
  exact sq_sum_le_card_mul_sum_sq

theorem matching_square (m : Tag → ℝ) (hB : ∀ i j, B i j = B j i) (hS : S.Nonempty) :
    matching m B S ^ 2 ≤ singlePart m (matching m B) S + pairPart B (matching m B) S := by
  have h := sum_le_sum fun i hi => row_square m hB (S := S) (i := i) hi
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr (card_pos.mpr hS))

def centered (w : Finset Tag → ℝ) (S : Finset Tag) := if S = ∅ then 0 else w S

def interaction (A : Finset Tag) (c : ℝ) (m : Tag → ℝ) (B : Tag → Tag → ℝ) : ℝ :=
  c * (∑ i ∈ A, m i ^ 2) + c ^ 2 * (∑ i ∈ A, ∑ j ∈ A.erase i, B i j ^ 2)

theorem matching_energy (A : Finset Tag) {c : ℝ} (hc : 0 ≤ c) (m : Tag → ℝ)
    (hB : ∀ i j, B i j = B j i) :
    energy A c (centered (matching m B)) ≤
      interaction A c m B * energy A c (matching m B) := by
  rw [interaction,add_mul]
  apply le_trans _ (add_le_add (single_sum_le A hc m (matching m B))
    (pair_sum_le A hc B (matching m B)))
  rw [← sum_add_distrib,energy]
  refine sum_le_sum fun S _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc _)
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h,centered,singlePart,pairPart]
  rw [centered,ite_eq_right h.ne_empty]
  exact matching_square m hB h

theorem energy_centered (A : Finset Tag) (c : ℝ) (w : Finset Tag → ℝ) :
    energy A c w = w ∅ ^ 2 + energy A c (centered w) := by
  rw [energy,energy,← add_sum_erase _ _ (empty_mem_powerset A),
    ← add_sum_erase _ (fun S => c ^ S.card * centered w S ^ 2) (empty_mem_powerset A)]
  simp only [card_empty,pow_zero,one_mul,centered,ite_true,zero_pow (by decide : 2 ≠ 0),zero_add]
  exact congrArg (_ + ·) (sum_congr rfl fun S hS => by rw [ite_eq_right (ne_of_mem_erase hS)])

theorem centered_le (A : Finset Tag) {c : ℝ} (hc : 0 ≤ c) (m : Tag → ℝ)
    (hB : ∀ i j, B i j = B j i) (ht : interaction A c m B ≤ 1 / 2) :
    energy A c (centered (matching m B)) ≤ 2 * interaction A c m B := by
  have h := matching_energy A hc m hB
  rw [energy_centered A c (matching m B),matching_empty,one_pow] at h
  have he : 0 ≤ energy A c (centered (matching m B)) :=
    sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hc _) (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_right ht he]

end Signs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
