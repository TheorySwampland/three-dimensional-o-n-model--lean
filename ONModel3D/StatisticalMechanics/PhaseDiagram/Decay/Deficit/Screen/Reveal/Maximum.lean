module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Law
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Ahead
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The maximum of the posterior means of a reading along a protocol, from an exponential
moment. The first step in the first section of non-gaussianity/positive/coarse.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω : Type} [MeasurableSpace Ω] {K k : ℕ} {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ} {ξ : Record K} {b s : ℝ}

theorem sum_law (hq : Regular q μ) : ∑ ξ, P.law q μ (fun _ _ => 1) ξ = 1 := by
  have h := P.mean_law (q := q) (μ := μ) fun _ => 1
  simp only [mul_one] at h
  rw [← h, Protocol.mean, P.total_eq hq _ fun _ => true, P.cond_const hq]

/-- The convexity of the exponential function for posterior means. -/
theorem exp_cond_le (hq : Regular q μ) (hF : Integrable F μ)
    (he : Integrable (fun ω => Real.exp |F ω|) μ) (k : ℕ) (ξ : Record K) :
    Real.exp |P.cond q μ k (fun _ => F) ξ| ≤
      P.cond q μ k (fun _ ω => Real.exp |F ω|) ξ := by
  set m := |P.cond q μ k (fun _ => F) ξ| with hm
  have h1 : m ≤ P.cond q μ k (fun _ ω => |F ω|) ξ := P.abs_cond_le hq fun _ => hF
  have h2 := P.cond_mono (k := k) (ξ := ξ) hq
    (Φ := fun _ ω => Real.exp m * |F ω| + Real.exp m * (1 - m))
    (fun _ => (hF.abs.const_mul _).add (integrable_const _)) (fun _ => he) fun _ ω => by
      have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (|F ω| - m)) (Real.exp_pos m).le
      rw [← Real.exp_add, add_sub_cancel] at h3
      linarith
  rw [P.cond_add hq (fun _ => hF.abs.const_mul _) (fun _ => integrable_const _), P.cond_smul,
    P.cond_const hq] at h2
  have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
  linarith

open scoped Classical in
/-- The weak maximal inequality for the posterior means. -/
theorem maximum_tail (hq : Regular q μ) (hF : Integrable F μ)
    (he : Integrable (fun ω => Real.exp |F ω|) μ) :
    ∑ ξ with ∃ k ≤ K, s ≤ |P.cond q μ k (fun _ => F) ξ|, P.law q μ (fun _ _ => 1) ξ ≤
      Real.exp (-s) * ∫ ω, Real.exp |F ω| ∂μ := by
  have hw := P.law_nonneg hq fun _ _ => zero_le_one
  set Y := fun k => P.cond q μ k (fun _ ω => Real.exp |F ω|) with hY
  have h1 := weak_maximal (t := Real.exp s) (X := Y K) (M := Y) hw
    (fun ξ => P.cond_nonneg hq fun _ _ => (Real.exp_pos _).le) (fun k => P.known_cond)
    fun k hk ξ => by
      rw [P.sum_law_mul hq, P.sum_law_mul hq]
      simp only [one_mul]
      rw [P.cond_cond hq le_rfl, P.cond_cond hq hk]
  have h2 : ∑ ξ, P.law q μ (fun _ _ => 1) ξ * Y K ξ = ∫ ω, Real.exp |F ω| ∂μ := by
    rw [← P.mean_law, Protocol.mean, P.total_eq hq _ fun _ => true,
      P.cond_cond hq (Nat.zero_le K), P.cond_posterior hq he]
    simp [Protocol.mass_zero, Protocol.like_zero]
  rw [h2] at h1
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos s), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos s).le) h1
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ξ hξ => ?_) fun ξ _ _ => hw ξ
  obtain ⟨k, hk, h3⟩ := (mem_filter_univ _).mp hξ
  exact (mem_filter_univ _).mpr
    ⟨k, hk, (Real.exp_le_exp.mpr h3).trans (exp_cond_le hq hF he k ξ)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
