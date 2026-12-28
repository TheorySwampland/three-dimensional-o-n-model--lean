module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Record.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite record estimate for the error of two estimators.
Multiplying the error on a row by its probability avoids dividing
by a probability tending to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Mesh

open Critical Filter MeasureTheory Scaling
open Cell (Row atom mean read)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {F : Ω → Field 2} {X : Ω → ℝ}
    {b : ℕ → Cut} {j : ℕ}

theorem mass (ν : ProbabilityMeasure Ω) (F : Ω → Field 2) (X : Ω → ℝ)
    (b : ℕ → Cut) (j : ℕ) (r : Row j) :
    ν.toMeasure.real (atom b j F r) * mean ν b j F X r =
      ∫ σ in atom b j F r, X σ ∂ν.toMeasure := by
  by_cases h : ν.toMeasure (atom b j F r) = 0
  · rw [Measure.restrict_eq_zero.mpr h, integral_zero_measure, Measure.real, h,
      ENNReal.toReal_zero, zero_mul]
  exact mul_div_cancel₀ _ (ENNReal.toReal_pos h (measure_ne_top _ _)).ne'

theorem loss (hF : Measurable F) (hX : ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1)
    (g : Row j → ℝ) (hg : ∀ r, g r ∈ Set.Icc (0:ℝ) 1) (b : ℕ → Cut) :
    (∫ σ, (mean ν b j F X (read b j (F σ)) - g (read b j (F σ))) ^ 2 ∂ν.toMeasure) ≤
      ∑ r, |(∫ σ in atom b j F r, X σ ∂ν.toMeasure) -
        ν.toMeasure.real (atom b j F r) * g r| := by
  let d (r) := mean ν b j F X r - g r
  let f (σ) := (d (read b j (F σ)))^2
  have hi : Integrable f ν.toMeasure := Cell.integrable_row ν b j hF (fun r => d r ^ 2)
  have he := integral_iUnion_fintype (Cell.measurable_atom b j hF) (Cell.disjoint b j F)
    (fun _ => hi.integrableOn)
  rw [Cell.partition, setIntegral_univ] at he
  refine he.le.trans (Finset.sum_le_sum fun r _ => ?_)
  have hd : |d r| ≤ 1 := by
    obtain ⟨hl, hu⟩ := Cell.mean_mem ν b j F hX r
    exact abs_le.mpr ⟨by unfold d; linarith only [hl, (hg r).2],
      by unfold d; linarith only [hu, (hg r).1]⟩
  have ha : Set.EqOn f (fun _ => d r ^ 2) (atom b j F r) := by
    intro σ hσ
    dsimp only [f]
    rw [show read b j (F σ) = r from hσ]
  rw [setIntegral_congr_fun (Cell.measurable_atom b j hF r) ha, setIntegral_const, smul_eq_mul,
    ← mass ν F X b j r, ← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
  exact mul_le_mul_of_nonneg_left (by
    change d r ^ 2 ≤ |d r|
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) hd) measureReal_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Mesh
end
