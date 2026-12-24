module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Swap
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Row
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Stretch
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Reading
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mean errors of the positive signs outside the zone, for the heights and for the
weights over the whole source, are smaller than every power of the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Retain (stretch stretch_anti stretch_sub stretch_pos)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n L : ℕ}

theorem card_source_le (L : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    ((box (L * R)).card : ℝ) ≤ (2 * L + 1) ^ 3 * (R:ℝ) ^ 3 := by
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  rw [Pressure.box_card, ← mul_pow]
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  linarith

theorem window_margin (hL : 1 ≤ L) {R m : ℕ} (hR : m ≤ R) {i : Site} (hi : i ∈ box (L * R)) :
    move i (box (m + (R - m))) ⊆ zone L R := fun y hy => by
  rw [Nat.add_sub_cancel' hR, Geometry.mem_move_box] at hy
  rw [zone, Pressure.box_mem_iff]
  rw [Pressure.box_mem_iff] at hi
  intro j
  have h4 := abs_le.mp (hy j)
  have h5 := hi j
  have h6 : (R : ℤ) ≤ (L * R : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left R hL
  push_cast at h4 h5 h6 ⊢
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

theorem measurable_heightGap (hβ : 0 ≤ β) (E : Axes N) (L R : ℕ) : Measurable (heightGap β E L R) := by
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.sub ?_ (measurable_height' hβ E.p i)
  simpa only [Span.lifted_some] using Span.measurable_lifted hβ (some (zone L R)) E.p i

theorem heightGap_le (hβ : 0 ≤ β) (E : Axes N) (L R : ℕ) (η : SpinConfiguration N) :
    heightGap β E L R η ≤ (box (L * R)).card := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by simp)
  have h1 := raised_mem hβ (zone L R) E.norm_p η i
  have h2 := height_mem hβ E η i
  linarith [h1.2, h2.1]

/-- The means of both errors. -/
theorem exists_gap (hβ : 0 ≤ β) (hL : 1 ≤ L) (hd : Span.HasDecay β E ν E.p)
    (hp : Span.HasPinning β E ν n) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ R : ℕ, max 1 (Span.reach n) ≤ R →
      ∫ η, heightGap β E L R η ∂(shade E ν).toMeasure ≤ C * (R:ℝ) ^ 3 * stretch c R ∧
      (∀ᵐ η ∂(shade E ν).toMeasure, 0 ≤ costGap β E n L R η) ∧
      Integrable (costGap β E n L R) (shade E ν).toMeasure ∧
      ∫ η, costGap β E n L R η ∂(shade E ν).toMeasure ≤ C * (R:ℝ) ^ 3 * stretch c R := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h1⟩ := exists_raise hβ E.norm_p hd
  obtain ⟨C₂, c₂, hc₂, h2⟩ := hp
  let c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  let C := max C₁ (max C₂ 0 * Real.exp (c₂ * Span.reach n))
  have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
  refine ⟨(2 * L + 1) ^ 3 * C, c, by positivity, hc, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR2 : Span.reach n ≤ R := (le_max_right _ _).trans hR
  have hcard := card_source_le L hR1
  have hs {c' : ℝ} (h : c ≤ c') : stretch c' R ≤ stretch c R := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg R) _)
  have hsum {f : Site → SpinConfiguration N → ℝ} (hi : ∀ i ∈ box (L * R), Integrable (f i)
      (shade E ν).toMeasure) (h : ∀ i ∈ box (L * R), ∫ η, f i η ∂(shade E ν).toMeasure ≤ C * stretch c R) :
      ∫ η, ∑ i ∈ box (L * R), f i η ∂(shade E ν).toMeasure ≤ (2 * L + 1) ^ 3 * C * (R:ℝ) ^ 3 * stretch c R := by
    rw [integral_finsetSum _ hi]
    refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (mul_nonneg hC (stretch_pos _ _).le)).trans_eq (by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hsum (fun i _ => ?_) fun i hi => ?_
    · refine Integrable.of_bound (Measurable.aestronglyMeasurable (Measurable.sub ?_
        (measurable_height' hβ E.p i))) 1 (.of_forall fun η => ?_)
      · simpa only [Span.lifted_some] using Span.measurable_lifted hβ (some (zone L R)) E.p i
      · have h3 := raised_mem hβ (zone L R) E.norm_p η i
        have h4 := height_mem hβ E η i
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (Span.height_le_raised hβ (amplitude_nonneg' _ _) _ i))]
        linarith [h3.2, h4.1]
    · have h3 := h1 (zone L R) i R (by
        have h4 := window_margin (m := 0) hL (Nat.zero_le R) hi
        rwa [zero_add, Nat.sub_zero] at h4)
      exact h3.trans (mul_le_mul (le_max_left _ _) (hs (min_le_left _ _)) (stretch_pos _ _).le hC)
  · have h3 : ∀ᵐ η ∂(shade E ν).toMeasure, ∀ i ∈ box (L * R),
        Span.raisedCost β E n (zone L R) i η ≤ Span.cost β E n i η := by
      refine (Finset.eventually_all _).mpr fun i hi => ?_
      exact ((h2 (zone L R) i (R - Span.reach n) (window_margin hL hR2 hi)).1).mono fun η h => h.2
    filter_upwards [h3] with η hη
    exact Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hη i hi)
  · exact integrable_finsetSum _ fun i hi =>
      (h2 (zone L R) i (R - Span.reach n) (window_margin hL hR2 hi)).2.1
  · refine hsum (fun i hi => (h2 (zone L R) i (R - Span.reach n) (window_margin hL hR2 hi)).2.1)
      fun i hi => ?_
    refine (h2 (zone L R) i (R - Span.reach n) (window_margin hL hR2 hi)).2.2.trans ?_
    have h3 : stretch c₂ ((R - Span.reach n : ℕ) : ℝ) ≤
        Real.exp (c₂ * Span.reach n) * stretch c₂ R := stretch_sub hc₂.le R (Span.reach n)
    have h4 : C₂ * stretch c₂ ((R - Span.reach n : ℕ) : ℝ) ≤
        max C₂ 0 * (Real.exp (c₂ * Span.reach n) * stretch c₂ R) :=
      mul_le_mul (le_max_left _ _) h3 (stretch_pos _ _).le (le_max_right _ _)
    refine h4.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (le_max_right _ _) (hs (min_le_right _ _)) (stretch_pos _ _).le hC

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
