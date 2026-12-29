module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Select a common dyadic response interval on a square of
horizontal displacements. The pool retains the two-dimensional count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (twoPoint)
open NonGaussian.Threshold (axial)
open Scaling.Thermal.Length.Return (Active)

variable {s k : ℕ} {y : Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}

def offset (p : ℤ × ℤ) : Site := ![0, p.1, p.2]

private theorem offset_injective : Function.Injective offset := by
  intro p q h
  exact Prod.ext (congrFun h 1) (congrFun h 2)

def horizontal (s : ℕ) : Finset Site :=
  (Ico (s : ℤ) (2 * (s : ℤ)) ×ˢ Ico (s : ℤ) (2 * (s : ℤ))).image offset

theorem mem_horizontal : y ∈ horizontal s ↔ y 0 = 0 ∧
    ((s : ℤ) ≤ y 1 ∧ y 1 < 2 * (s : ℤ)) ∧ ((s : ℤ) ≤ y 2 ∧ y 2 < 2 * (s : ℤ)) := by
  constructor
  · intro hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
    exact ⟨rfl, mem_Ico.mp hp₁, mem_Ico.mp hp₂⟩
  · rintro ⟨h₀, h₁, h₂⟩
    refine mem_image.mpr ⟨(y 1, y 2), mem_product.mpr ⟨mem_Ico.mpr h₁, mem_Ico.mpr h₂⟩, ?_⟩
    funext i
    fin_cases i
    · exact h₀.symm
    · rfl
    · rfl

theorem horizontal_card (s : ℕ) : (horizontal s).card = s^2 := by
  have hi : (Ico (s : ℤ) (2 * (s : ℤ))).card = s := by rw [Int.card_Ico]; omega
  rw [horizontal, card_image_of_injective _ offset_injective, card_product, hi, pow_two]

theorem horizontal_bounds (hν : Active ν) (hy : y ∈ horizontal s) :
    axial ν (6 * s) ≤ twoPoint ν y ∧ twoPoint ν y ≤ axial ν s := by
  obtain ⟨h₀, h₁, h₂⟩ := mem_horizontal.mp hy
  constructor
  · apply hν.magnetic_order.axis_le
    rw [Fin.sum_univ_three, h₀]
    omega
  apply hν.magnetic_order.le_axis
  refine le_trans ?_ (norm_le_pi_norm _ 1)
  rw [Int.norm_eq_abs, ← Int.cast_abs]
  exact_mod_cast h₁.1.trans (le_abs_self _)

def interval (ν : ProbabilityMeasure (SpinConfiguration 2)) (s j : ℕ) : Finset Site :=
  (horizontal s).filter fun y => 2^j * axial ν (6 * s) ≤ twoPoint ν y ∧
    twoPoint ν y ≤ 2^(j + 1) * axial ν (6 * s)

private theorem dyadic {a b : ℝ} (ha : 0 ≤ a) (hl : a ≤ b) (hu : b ≤ 2^k * a) :
    ∃ j ∈ range (k + 1), 2^j * a ≤ b ∧ b ≤ 2^(j + 1) * a := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul] at hu
    exact ⟨0, by simp, by simpa using hl, by norm_num; linarith only [hu, ha]⟩
  | succ k ih =>
    by_cases h : b ≤ 2^k * a
    · obtain ⟨i, hi, hb⟩ := ih h
      exact ⟨i, mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self _)), hb⟩
    exact ⟨k, mem_range.mpr (by omega), (not_le.mp h).le, hu⟩

private theorem abundant (hν : Active ν) (h : axial ν s ≤ 2^k * axial ν (6 * s)) :
    ∃ i ∈ range (k + 1), s^2 ≤ (k + 1) * (interval ν s i).card := by
  obtain ⟨i, hi, hmax⟩ := exists_max_image (range (k + 1)) (fun i => (interval ν s i).card)
    ⟨0, mem_range.mpr (by omega)⟩
  have hcover : horizontal s ⊆ (range (k + 1)).biUnion (interval ν s) := by
    intro y hy
    obtain ⟨hl, hu⟩ := horizontal_bounds hν hy
    obtain ⟨j, hj, hd⟩ := dyadic (hν.axial_nonneg _) hl (hu.trans h)
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hy, hd⟩⟩
  have hc := (card_le_card hcover).trans card_biUnion_le
  rw [horizontal_card] at hc
  refine ⟨i, hi, hc.trans ?_⟩
  simpa only [card_range, smul_eq_mul] using sum_le_card_nsmul _ _ _ hmax

structure Pool (ν : ProbabilityMeasure (SpinConfiguration 2)) (s k : ℕ) (g : ℝ) where
  points : Finset Site
  size : s^2 ≤ (k + 1) * points.card
  inside : points ⊆ horizontal s
  price : ∀ y ∈ points, g / 4 ≤ twoPoint ν y ∧ twoPoint ν y ≤ g / 2
  lower : 2 * axial ν (6 * s) ≤ g
  upper : g ≤ 4 * axial ν s

theorem find_pool (hν : Active ν) (hs : 1 ≤ s) (h : axial ν s ≤ 2^k * axial ν (6 * s)) :
    ∃ g, Nonempty (Pool ν s k g) := by
  obtain ⟨i, _, hi⟩ := abundant hν h
  let g := 4 * (2^i * axial ν (6 * s))
  have hp := hν.axial_pos (6 * s)
  have he (y) (hy : y ∈ interval ν s i) : g / 4 ≤ twoPoint ν y ∧ twoPoint ν y ≤ g / 2 := by
    obtain ⟨_, hl, hu⟩ := mem_filter.mp hy
    rw [pow_succ] at hu
    unfold g
    constructor <;> linarith only [hl, hu]
  refine ⟨g, ⟨interval ν s i, hi, filter_subset _ _, he, ?_, ?_⟩⟩
  · have ht := one_le_pow₀ (n := i) (by norm_num : (1 : ℝ) ≤ 2)
    unfold g
    linarith only [hp, mul_le_mul_of_nonneg_right ht hp.le]
  have hpairs : (interval ν s i).Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_left ((pow_pos (show 0 < s from hs) 2).trans_le hi))
  obtain ⟨y, hy⟩ := hpairs
  linarith only [(he _ hy).1, (horizontal_bounds hν (mem_filter.mp hy).1).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
end
