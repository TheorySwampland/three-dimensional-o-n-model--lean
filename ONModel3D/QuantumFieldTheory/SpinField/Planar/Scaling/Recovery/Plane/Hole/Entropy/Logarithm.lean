module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Entropy.Marginal
import Mathlib.Tactic.Ring

/-! Separate the logarithm of the retained marginal and the conditional factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Entropy

open Finset MeasureTheory UniqueCFT.Entropy Scaling.Equator.Loop.Time.Light.Wave
open Scaling.Equator.Prior.Square (shannon)
open scoped BigOperators Classical
variable {α ι : Type*} [DecidableEq α] (μ : ProbabilityMeasure (α → Bool))
    {D : Finset α}

theorem sum_log_reference (B : Finset α) (S : Finset ι) (Y Z : ι → Finset α)
    (hy : ∀ i, Y i ⊆ D) (hz : ∀ i, Z i ⊆ D) :
    (∑ p : Pattern D, weight μ p *
        Real.log (weight μ p / (weight μ (rest B p) * ∏ i ∈ S, factor μ (hy i) (hz i) p))) =
      shannon μ (D \ B) - shannon μ D +
        ∑ i ∈ S, (shannon μ (Y i ∪ Z i) - shannon μ (Z i)) := by
  have he (p : Pattern D) :
      weight μ p * Real.log (weight μ p / (weight μ (rest B p) * ∏ i ∈ S, factor μ (hy i) (hz i) p)) =
        weight μ p * Real.log (weight μ p) - weight μ p * Real.log (weight μ (rest B p)) -
          ∑ i ∈ S, weight μ p * Real.log (factor μ (hy i) (hz i) p) := by
    by_cases hp : weight μ p = 0
    · simp only [hp, zero_mul, sum_const_zero, sub_self]
    have h : 0 < weight μ p := lt_of_le_of_ne (weight_nonneg μ p) (Ne.symm hp)
    have hr : weight μ (rest B p) ≠ 0 :=
      (h.trans_le (weight_restrict_le μ sdiff_subset p)).ne'
    have hf (i : ι) (_ : i ∈ S) : factor μ (hy i) (hz i) p ≠ 0 := (factor_pos μ _ _ h).ne'
    have hP : (∏ i ∈ S, factor μ (hy i) (hz i) p) ≠ 0 := prod_ne_zero_iff.mpr hf
    rw [Real.log_div hp (mul_ne_zero hr hP), Real.log_mul hr hP, Real.log_prod hf, ← mul_sum]
    ring
  have hfactor :
      (∑ p : Pattern D, ∑ i ∈ S, weight μ p * Real.log (factor μ (hy i) (hz i) p)) =
        -(∑ i ∈ S, (shannon μ (Y i ∪ Z i) - shannon μ (Z i))) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_log_factor μ (hy i) (hz i)]
    ring
  simp_rw [he, sum_sub_distrib]
  rw [hfactor, show (∑ p : Pattern D, weight μ p * Real.log (weight μ (rest B p))) =
      -shannon μ (D \ B) from sum_log_restrict μ sdiff_subset]
  have hD : (∑ p : Pattern D, weight μ p * Real.log (weight μ p)) = -shannon μ D := by
    rw [shannon, neg_neg]
  rw [hD, ← sum_sub_distrib]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Entropy
end
