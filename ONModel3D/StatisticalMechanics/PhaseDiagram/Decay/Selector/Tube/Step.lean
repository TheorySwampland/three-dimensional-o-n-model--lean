module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! A smooth step which is almost linear, for the logarithmic profile of the trial function
of a thin tube, plateau/tube.md, (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Trial

open MeasureTheory Set

/-- A smooth plateau on the unit interval. -/
def plateau (a t : ℝ) : ℝ := Real.smoothTransition (t / a) * Real.smoothTransition ((1 - t) / a)

theorem contDiff_plateau (a : ℝ) : ContDiff ℝ 1 (plateau a) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.div_const a)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const a))

theorem plateau_nonneg (a t : ℝ) : 0 ≤ plateau a t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem plateau_le_one (a t : ℝ) : plateau a t ≤ 1 :=
  (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem plateau_out {a t : ℝ} (ha : 0 < a) (ht : t ≤ 0 ∨ 1 ≤ t) : plateau a t = 0 := by
  rcases ht with ht | ht
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht ha.le), zero_mul]
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (x := (1 - t) / a)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le), mul_zero]

theorem plateau_in {a t : ℝ} (ha : 0 < a) (h1 : a ≤ t) (h2 : t ≤ 1 - a) : plateau a t = 1 := by
  rw [plateau, Real.smoothTransition.one_of_one_le ((one_le_div₀ ha).mpr h1),
    Real.smoothTransition.one_of_one_le ((one_le_div₀ ha).mpr (by linarith)), one_mul]

/-- A step of class `C ^ 2` with a slope close to one. -/
theorem exists_step {κ : ℝ} (hκ : 0 < κ) : ∃ S : ℝ → ℝ, ContDiff ℝ 2 S ∧ (∀ t ≤ 0, S t = 0) ∧
    (∀ t, 1 ≤ t → S t = 1) ∧ (∀ t, 0 ≤ S t ∧ S t ≤ 1) ∧ (∀ t, |deriv S t| ≤ 1 + κ) ∧
      ∀ t, t ≤ 0 ∨ 1 ≤ t → deriv S t = 0 := by
  let a := κ / (2 * (1 + κ))
  have ha : 0 < a := by positivity
  have ha2 : 2 * a < 1 := by
    simp only [a]
    rw [mul_div_assoc', div_lt_one (by positivity)]
    linarith
  have hc := (contDiff_plateau a).continuous
  have hi (s t : ℝ) : IntervalIntegrable (plateau a) volume s t := hc.intervalIntegrable s t
  let m := ∫ t in (0:ℝ)..1, plateau a t
  have hm : 1 - 2 * a ≤ m := by
    have h1 : ∫ t in a..(1 - a), plateau a t = 1 - 2 * a := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) fun t ht => ?_]
      · simp
        ring
      · rw [uIcc_of_le (by linarith)] at ht
        exact plateau_in ha ht.1 ht.2
    have h2 : m = (∫ t in (0:ℝ)..a, plateau a t) + (∫ t in a..(1 - a), plateau a t) +
        ∫ t in (1 - a)..1, plateau a t := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
        intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
    have h3 := intervalIntegral.integral_nonneg (μ := volume) (a := 0) (b := a) ha.le
      fun t _ => plateau_nonneg a t
    have h4 := intervalIntegral.integral_nonneg (μ := volume) (a := 1 - a) (b := 1) (by linarith)
      fun t _ => plateau_nonneg a t
    linarith
  have hm0 : 0 < m := by linarith
  let S (t : ℝ) : ℝ := (∫ s in (0:ℝ)..t, plateau a s) / m
  have hd (t : ℝ) : HasDerivAt S (plateau a t / m) t :=
    (intervalIntegral.integral_hasDerivAt_right (hi 0 t) (hc.stronglyMeasurableAtFilter _ _)
      hc.continuousAt).div_const m
  have hds : deriv S = fun t => plateau a t / m := funext fun t => (hd t).deriv
  have hzero (t : ℝ) (ht : t ≤ 0) : S t = 0 := by
    simp only [S]
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun s hs => ?_]
    · simp
    · rw [uIcc_of_ge ht] at hs
      exact plateau_out ha (.inl hs.2)
  have hmono : Monotone S := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by
    rw [hds]
    exact div_nonneg (plateau_nonneg a t) hm0.le
  have hone (t : ℝ) (ht : 1 ≤ t) : S t = 1 := by
    simp only [S]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 t),
      intervalIntegral.integral_congr (a := 1) (b := t) (g := fun _ => (0:ℝ)) fun s hs => ?_]
    · simp only [intervalIntegral.integral_zero, add_zero]
      exact div_self hm0.ne'
    · rw [uIcc_of_le ht] at hs
      exact plateau_out ha (.inr hs.1)
  refine ⟨S, ?_, hzero, hone, fun t => ⟨?_, ?_⟩, fun t => ?_, fun t ht => ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
    rw [hds]
    exact (contDiff_plateau a).div_const m
  · exact (hzero (min t 0) (min_le_right _ _)).symm.trans_le (hmono (min_le_left _ _))
  · exact (hmono (le_max_left t 1)).trans_eq (hone _ (le_max_right _ _))
  · rw [hds]
    dsimp only
    rw [abs_of_nonneg (div_nonneg (plateau_nonneg a t) hm0.le), div_le_iff₀ hm0]
    have h1 : (1 + κ) * (1 - 2 * a) = 1 := by
      simp only [a]
      field_simp
      ring
    nlinarith [plateau_le_one a t, mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 + κ)]
  · rw [hds]
    dsimp only
    rw [plateau_out ha ht, zero_div]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Trial
end
