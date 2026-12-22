module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-! Dyadic upper records in the two-length selection of growth/budget.md.
The sequence is the base-two logarithm of the box susceptibility. Equal
values of the tilted sequence are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget

open Filter

/-- Record on the entire history, including the unit radius. -/
def IsRecord (x : ℕ → ℝ) (p : ℝ) (j : ℕ) : Prop :=
  ∀ i ≤ j, x i - p * i ≤ x j - p * j

/-- The upper half of the sliding estimate (2) in dyadic coordinates. -/
def Growth (x : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ≤ j → x j - x i ≤ 2 * ((j : ℝ) - i) + C

variable {x : ℕ → ℝ} {p q C : ℝ} {i j : ℕ}

theorem record_zero (x : ℕ → ℝ) (p : ℝ) : IsRecord x p 0 := by
  intro i hi
  rw [Nat.eq_zero_of_le_zero hi]

theorem IsRecord.of_le (hj : IsRecord x p j) (h : q ≤ p) : IsRecord x q j := by
  intro i hi
  have hd := mul_nonneg (sub_nonneg.mpr h)
    (sub_nonneg.mpr (Nat.cast_le.mpr hi : (i : ℝ) ≤ j))
  linarith only [hj i hi, hd]

theorem IsRecord.lower (hj : IsRecord x p j) : x 0 + p * j ≤ x j := by
  have h := hj 0 (Nat.zero_le _)
  rw [Nat.cast_zero, mul_zero] at h
  linarith only [h]

/-- An interval starting at a record contains a maximizer which is also a
global record. Beyond it the increment is at most the slope times the gap. -/
theorem IsRecord.select (hi : IsRecord x p i) (hij : i ≤ j) :
    ∃ v, i ≤ v ∧ v ≤ j ∧ IsRecord x p v ∧ x j - x v ≤ p * ((j : ℝ) - v) := by
  obtain ⟨v, hv, hm⟩ := (Finset.Icc i j).exists_max_image (fun t => x t - p * t)
    ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩
  obtain ⟨hiv, hvj⟩ := Finset.mem_Icc.mp hv
  refine ⟨v, hiv, hvj, ?_, ?_⟩
  · intro t ht
    rcases le_total i t with h | h
    · exact hm t (Finset.mem_Icc.mpr ⟨h, ht.trans hvj⟩)
    · exact (hi t h).trans (hm i (Finset.mem_Icc.mpr ⟨le_rfl, hij⟩))
  · linarith only [hm j (Finset.mem_Icc.mpr ⟨hij, le_rfl⟩)]

/-- Unbounded growth of the tilted sequence supplies arbitrarily late records. -/
theorem frequently_record (h : ∀ b : ℝ, ∃ n : ℕ, b < x n - p * n) :
    ∃ᶠ j in atTop, IsRecord x p j := by
  refine frequently_atTop.mpr fun a => ?_
  obtain ⟨u, _, hmax⟩ := (Finset.Icc 0 a).exists_max_image (fun t => x t - p * t)
    ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
  obtain ⟨n, hn⟩ := h (x u - p * u)
  obtain ⟨v, _, _, hv, he⟩ := (record_zero x p).select (Nat.zero_le n)
  refine ⟨v, ?_, hv⟩
  by_contra! hlt
  linarith only [hmax v (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hlt.le⟩), hn, he]

theorem Growth.nonneg (h : Growth x C) : 0 ≤ C := by
  simpa using h (le_refl 0)

/-- Uniform cost of every integer step in a gap. -/
theorem Growth.linear (h : Growth x C) (hij : i ≤ j) :
    x j - x i ≤ (2 + C) * ((j : ℝ) - i) := by
  rcases hij.eq_or_lt with he | hl
  · rw [he, sub_self, sub_self, mul_zero]
  have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hl
  linarith only [h hij, mul_nonneg h.nonneg (sub_nonneg.mpr hle)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget
end
