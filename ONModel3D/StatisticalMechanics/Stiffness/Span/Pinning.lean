module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Raise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The weights change little in the mean if the signs of both colours are
positive outside a distant surface, continuity/span.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory
open Color (amplitude height shade)
open Local (layer)
open Mark (Axes)
open Retain (stretch stretch_pos HasPowerTail)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

/-- continuity/span.md (7). -/
theorem hasPinning (hβ : 0 < β) (hn : 1 ≤ n) (hpos : IsPositive β E ν) (hm : HasMoments β E ν n)
    (h : HasDecay β E ν E.p) (h' : HasDecay β E ν E.q) (ht : HasPowerTail β E ν E.p)
    (ht' : HasPowerTail β E ν E.q) : HasPinning β E ν n := by
  obtain ⟨C, c, hC, hc, h0⟩ := exists_dose hβ.le hn hm h h' ht ht' le_rfl (by norm_num)
  refine ⟨2 * C, c, hc, fun Λ i l hΛ => ?_⟩
  have hW : move i (box (reach n)) ⊆ Λ := (window_mono (by omega)).trans hΛ
  have hae : ∀ᵐ η ∂(shade E ν).toMeasure, raisedCost β E n Λ i η ∈ Set.Icc 1 (cost β E n i η) ∧
      cost β E n i η - raisedCost β E n Λ i η ≤ 2 * (cost β E n i η * dose β E n (layer Λ) i η) := by
    filter_upwards [hpos] with η hη
    exact cost_sub_le hβ hn hη hW
  have h1 := h0 i l (layer Λ) (Nat.cast_nonneg l) fun z hz w hw =>
    le_dist_of_not_mem hΛ hz (Finset.mem_sdiff.mp hw).2
  simp only [Real.rpow_one] at h1
  let f (η : SpinConfiguration N) := cost β E n i η - raisedCost β E n Λ i η
  have hf : Measurable f :=
    (measurable_cost hβ.le E hn i).sub (measurable_raisedCost hβ.le E hn Λ i)
  have hf0 : 0 ≤ᵐ[(shade E ν).toMeasure] f := by
    filter_upwards [hae] with η hη
    exact sub_nonneg.mpr hη.1.2
  have h2 : ∫⁻ η, ENNReal.ofReal (f η) ∂(shade E ν).toMeasure ≤
      ENNReal.ofReal (2 * C * stretch c l) := by
    have h3 : ∫⁻ η, ENNReal.ofReal (f η) ∂(shade E ν).toMeasure ≤ ∫⁻ η, ENNReal.ofReal 2 *
        ENNReal.ofReal (cost β E n i η * dose β E n (layer Λ) i η) ∂(shade E ν).toMeasure := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with η hη
      rw [← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal hη.2
    refine h3.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc, ENNReal.ofReal_mul zero_le_two]
    exact mul_le_mul_of_nonneg_left h1 zero_le
  refine ⟨hae.mono fun η hη => hη.1, ⟨hf.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hf0]
    exact h2.trans_lt ENNReal.ofReal_lt_top
  · refine (integral_eq_lintegral_of_nonneg_ae hf0 hf.aestronglyMeasurable).trans_le ?_
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg zero_le_two hC)
      (stretch_pos _ _).le) h2

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
