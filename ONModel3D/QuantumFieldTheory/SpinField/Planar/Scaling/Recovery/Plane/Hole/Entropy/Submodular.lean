module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Entropy.Logarithm
public import UniqueCFT.Entropy.SubmodularInfo
import Mathlib.Tactic.Linarith

/-! Shannon submodularity from positivity of the one-hole relative entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Entropy

open Finset MeasureTheory UniqueCFT.Entropy Scaling.Equator.Loop.Time.Light.Wave
open Scaling.Equator.Prior.Square (shannon)
open scoped BigOperators Classical

private theorem relative_nonneg {κ : Type*} [Fintype κ] (a b : κ → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hs : ∀ x, 0 < a x → 0 < b x)
    (hm : ∑ x, a x = ∑ x, b x) :
    0 ≤ ∑ x, a x * Real.log (a x / b x) := by
  calc
    _ = ∑ x, (a x - b x) := by rw [sum_sub_distrib, hm, sub_self]
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      by_cases he : a x = 0
      · simpa only [he, zero_sub, zero_mul, neg_nonpos] using hb x
      have hp := lt_of_le_of_ne (ha x) (Ne.symm he)
      have hq := hs x hp
      have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hp.ne', Real.log_div hq.ne' hp.ne', mul_sub] at hl
      rw [Real.log_div hp.ne' hq.ne', mul_sub]
      linarith only [hl]

variable {α : Type*} [DecidableEq α] (μ : ProbabilityMeasure (α → Bool))
    {Y Z D : Finset α}

theorem single_nonneg (hy : Y ⊆ D) (hz : Z ⊆ D \ Y) :
    0 ≤ shannon μ (D \ Y) - shannon μ D + (shannon μ (Y ∪ Z) - shannon μ Z) := by
  let b (p : Pattern D) := weight μ (rest Y p) * factor μ hy (hz.trans sdiff_subset) p
  have h := relative_nonneg (weight μ) b (weight_nonneg μ) (fun p =>
    mul_nonneg (weight_nonneg μ _) (factor_nonneg μ _ _ p))
    (fun p hp => mul_pos (hp.trans_le (weight_restrict_le μ sdiff_subset p))
      (factor_pos μ _ _ hp))
    ((sum_weight μ D).trans (sum_single_reference μ hy hz).symm)
  have hlog := sum_log_reference μ Y ({()} : Finset Unit) (fun _ => Y) (fun _ => Z)
    (fun _ => hy) (fun _ => hz.trans sdiff_subset)
  simp only [sum_singleton, prod_singleton] at hlog
  exact h.trans_eq hlog

theorem shannon_submodular : Submodular (shannon μ) := by
  intro A B
  have hy : A \ B ⊆ A ∪ B := sdiff_subset.trans subset_union_left
  have hz : A ∩ B ⊆ (A ∪ B) \ (A \ B) := by
    intro x hx
    have h := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨mem_union_left _ h.1, fun hn => (mem_sdiff.mp hn).2 h.2⟩
  have h := single_nonneg μ hy hz
  have h₁ : (A ∪ B) \ (A \ B) = B := by
    ext x
    simp only [mem_sdiff, mem_union]
    tauto
  have h₂ : A \ B ∪ A ∩ B = A := by
    ext x
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  rw [h₁,h₂] at h
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Entropy
end
