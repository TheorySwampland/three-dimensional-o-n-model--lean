module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Test
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price of testing a rare finite word. A private channel gives a
uniform lower bound on each single-letter probability and consequently
an exponential volume bound for the supremum norm of a local test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal

open Reference Reading Reading.Orbit MeasureTheory Finset
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} (hk : K.push q = q)

include hk in
theorem lower :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (x : ↥(box n) → A),
      Real.exp (-(B*(n+1:ℝ)^3)) ≤ entries q (box n) x := by
  obtain ⟨κ,hκ,h⟩ := K.positive
  have hq : Lower q κ := hk ▸ K.lower q hκ.le h
  refine ⟨8 * |Real.log κ|,by positivity,fun n x => ?_⟩
  have hcard : ((box n).card:ℝ) ≤ 8 * (n+1:ℝ)^3 := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    push_cast
    rw [show (8:ℝ) = 2^3 by norm_num,← mul_pow]
    gcongr
    linarith
  refine le_trans ?_ (hq.entries (box n) x)
  rw [← Real.exp_log hκ,← Real.exp_mul_natCast,Real.log_exp,Real.exp_le_exp]
  calc
    _ = -(|Real.log κ| * (8 * (n+1:ℝ)^3)) := by ring
    _ ≤ -(|Real.log κ| * (box n).card) := neg_le_neg
      (mul_le_mul_of_nonneg_left hcard (abs_nonneg _))
    _ ≤ _ := by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_abs_le _) (Nat.cast_nonneg _)

include hk in
theorem entry (S : Finset Site) (a : (↥S → A) → ℝ) (x : ↥S → A) :
    entries q S x * |a x| ≤ ‖(Hilbert.tests q).expand S a‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,sq_abs]
  have hu : entries q S x ≤ 1 := (Erase.marginal hk S).le_one x
  have hn : 0 ≤ entries q S x := measureReal_nonneg
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one hn hu (by decide : (2:ℕ) ≠ 0))
    (sq_nonneg _)) ?_
  exact (single_le_sum (f := fun y => entries q S y * a y ^ 2)
    (fun _ _ => mul_nonneg measureReal_nonneg (sq_nonneg _)) (mem_univ x)).trans_eq
      ((source hk).norm_expand S a).symm

include hk in
theorem price :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (a : (↥(box n) → A) → ℝ) (x : ↥(box n) → A),
      |a x| ≤ Real.exp (B*(n+1:ℝ)^3) * ‖(Hilbert.tests q).expand (box n) a‖ := by
  obtain ⟨B,hB,he⟩ := lower hk
  refine ⟨B,hB,fun n a x => ?_⟩
  have ht := (mul_le_mul_of_nonneg_right (he n x) (abs_nonneg (a x))).trans (entry hk _ a x)
  rwa [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal
