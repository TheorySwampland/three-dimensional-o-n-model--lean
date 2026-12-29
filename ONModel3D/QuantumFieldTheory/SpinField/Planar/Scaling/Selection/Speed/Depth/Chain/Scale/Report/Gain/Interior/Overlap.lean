module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Dual.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer a finite observable between laws on the common likelihood window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Finset MeasureTheory Reference
open Meet (Pair contrast)
open Meet.Reading (record)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A}

/-- The two atom weights are within a factor of two on this set. -/
def good (p q : Letters A) (W : Finset Site) (x : ↥W → A) : Prop :=
  |contrast (entries p W x) (entries q W x)| ≤ 1 / 3

/-- Preserve the observable on the common likelihood window. -/
def sharp (p q : Letters A) (W : Finset Site) (F : (↥W → A) → ℝ) (x : ↥W → A) : ℝ :=
  if good p q W x then F x else 0

/-- Indicator of the discarded atoms. -/
def discarded (p q : Letters A) (W : Finset Site) (x : ↥W → A) : ℝ :=
  if good p q W x then 0 else 1

omit [Fintype A] [MeasurableSingletonClass A] in
theorem good_ratio (W : Finset Site) (x : ↥W → A) (h : good p q W x) :
    entries q W x ≤ 2 * entries p W x ∧ entries p W x ≤ 2 * entries q W x := by
  have hp : 0 ≤ entries p W x := measureReal_nonneg
  have hq : 0 ≤ entries q W x := measureReal_nonneg
  rcases (add_nonneg hp hq).eq_or_lt with hz | hz
  · constructor <;> linarith only [hp, hq, hz]
  unfold good at h
  rw [contrast, abs_div, abs_of_pos hz, div_le_iff₀ hz, abs_le] at h
  constructor <;> linarith only [h.1, h.2]

theorem sharp_moment (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (W : Finset Site) {k : ℕ} (hk : 0 < k) (F : (↥W → A) → ℝ) :
    (table q hq W).mean (fun x => |sharp p q W F x| ^ k) ≤
      2 * (table p hp W).mean (fun x => |F x| ^ k) := by
  change (∑ x, entries q W x * |sharp p q W F x| ^ k) ≤
    2 * (∑ x, entries p W x * |F x| ^ k)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases h : good p q W x
  · rw [sharp, ite_eq_left h, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (good_ratio W x h).1 (pow_nonneg (abs_nonneg _) _)
  rw [sharp, ite_eq_right h, abs_zero, zero_pow hk.ne', mul_zero]
  have := (hp W x).le
  positivity

theorem discarded_moment (hq : ∀ S x, 0 < entries q S x) (W : Finset Site) (k : ℕ) :
    (table q hq W).mean (discarded p q W) ≤ 2 * 3 ^ k * (record p q W).moment k := by
  change (∑ x, entries q W x * discarded p q W x) ≤
    2 * 3 ^ k * (∑ x, ((entries p W x + entries q W x) / 2) *
      |contrast (entries p W x) (entries q W x)| ^ k)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hp : 0 ≤ entries p W x := measureReal_nonneg
  have hq := (hq W x).le
  by_cases h : good p q W x
  · simp only [discarded, ite_eq_left h, mul_zero]
    positivity
  have hc : 1 ≤ 3 * |contrast (entries p W x) (entries q W x)| := by
    have hh := lt_of_not_ge h
    linarith only [hh]
  rw [discarded, ite_eq_right h, mul_one]
  calc
    _ ≤ (entries p W x + entries q W x) *
        (3 * |contrast (entries p W x) (entries q W x)|) ^ k :=
      (le_add_of_nonneg_left hp).trans (le_mul_of_one_le_right (add_nonneg hp hq) (one_le_pow₀ hc))
    _ = _ := by rw [mul_pow]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
