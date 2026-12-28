module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Add a small square on the diameter and the same constant on the
arc. The floor at the pole preserves the boundary match and leaves
the anchor and its tangent unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Real MeasureTheory Filter Set
open Half (remainder remainder_eq remainder_continuous)
open scoped Topology

def lowerLog (F : ℝ → ℝ) (s c ε u : ℝ) := log (diameterNorm F s c u + ε * u ^ 2)

def upperLog (F : ℝ → ℝ) (s c ε r : ℝ) := log (arcNorm F s c r + ε)

variable {F : ℝ → ℝ} {c ε : ℝ}

@[simp] theorem lowerLog_zero (F : ℝ → ℝ) (s c ε : ℝ) : lowerLog F s c ε 0 = 0 := by
  simp [lowerLog]

theorem lowerLog_pos (F : ℝ → ℝ) (s c : ℝ) (he : 0 < ε) (u : ℝ) :
    0 < diameterNorm F s c u + ε * u ^ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  exact add_pos_of_nonneg_of_pos (by unfold diameterNorm; positivity)
    (mul_pos he (sq_pos_of_ne_zero hu))

theorem upperLog_pos (F : ℝ → ℝ) (s c : ℝ) (he : 0 < ε) (r : ℝ) :
    0 < arcNorm F s c r + ε :=
  add_pos_of_nonneg_of_pos (by unfold arcNorm; split <;> positivity) he

theorem lowerLog_continuous (h : Density F) (s : ℝ)
    (hc : c ∈ Ioo (0 : ℝ) 1) (he : 0 < ε) : ContinuousOn (lowerLog F s c ε) (Icc (-1) 1) :=
  ((diameter_norm_continuous h hc s).add (continuousOn_const.mul (continuousOn_id.pow 2))).log
    fun u _ => (lowerLog_pos _ _ _ he u).ne'

theorem upperLog_continuous (h : Density F) (s c : ℝ) (he : 0 < ε) :
    ContinuousOn (upperLog F s c ε) (Icc 0 1) :=
  ((arc_norm_continuous h c s).add continuousOn_const).log
    fun r _ => (upperLog_pos _ _ _ he r).ne'

theorem lowerLog_smooth (h : ContDiff ℝ 2 F) (s : ℝ)
    (hc : c ∈ Ioo (0 : ℝ) 1) (he : 0 < ε) : ContDiffAt ℝ 2 (lowerLog F s c ε) 0 :=
  ((diameter_norm_smooth h hc s).add (contDiffAt_const.mul (contDiffAt_id.pow 2))).log
    (lowerLog_pos _ _ _ he 0).ne'

theorem lowerLog_split (F : ℝ → ℝ) (s c ε u : ℝ) :
    lowerLog F s c ε u = deriv (lowerLog F s c ε) 0 * u +
      u ^ 2 * remainder (lowerLog F s c ε) u := by
  rw [remainder_eq, lowerLog_zero]
  ring

theorem lowerLog_integrable (h : Density F) (h₂ : ContDiff ℝ 2 F) (s : ℝ)
    (hc : c ∈ Ioo (0 : ℝ) 1) (he : 0 < ε) :
    IntegrableOn (folded (lowerLog F s c ε)) (Ioo 0 1) :=
  integrable_folded (remainder_continuous (lowerLog_continuous h s hc he)
    (lowerLog_smooth h₂ s hc he)) (lowerLog_split _ _ _ _)

theorem upperLog_integrable (h : Density F) (s c : ℝ) (he : 0 < ε) :
    IntegrableOn (upperLog F s c ε) (Ioo 0 1) :=
  ((upperLog_continuous h s c he).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem matched_log (h : Density F) (h₂ : ContDiff ℝ 2 F) (s : ℝ)
    (hc : c ∈ Ioo (0 : ℝ) 1) (he : 0 < ε) :
    Matched 0 (-deriv (lowerLog F s c ε) 0 / 2)
      (fun u => -remainder (lowerLog F s c ε) u / 2) (fun r => -upperLog F s c ε r / 2) := by
  have hr := remainder_continuous (lowerLog_continuous h s hc he) (lowerLog_smooth h₂ s hc he)
  refine ⟨hr.neg.div_const 2, (upperLog_continuous h s c he).neg.div_const 2, ?_, ?_⟩
  · have hm := lowerLog_split F s c ε 1
    have hk : lowerLog F s c ε 1 = upperLog F s c ε 0 := by
      simp [lowerLog, diameterNorm, upperLog, arcNorm, height]
    rw [hk] at hm
    linarith only [hm]
  have hm := lowerLog_split F s c ε (-1)
  have hk : lowerLog F s c ε (-1) = upperLog F s c ε 1 := by
    norm_num [lowerLog, diameterNorm, upperLog, arcNorm, height]
  rw [hk] at hm
  linarith only [hm]

theorem log_cost (h : Density F) (h₂ : ContDiff ℝ 2 F) (s : ℝ)
    (hc : c ∈ Ioo (0 : ℝ) 1) (he : 0 < ε) :
    cost (fun u => -remainder (lowerLog F s c ε) u / 2) (fun r => -upperLog F s c ε r / 2) =
      -totalCost (lowerLog F s c ε) (upperLog F s c ε) / 2 := by
  have hr := remainder_continuous (lowerLog_continuous h s hc he) (lowerLog_smooth h₂ s hc he)
  rw [totalCost_eq hr (lowerLog_split _ _ _ _), cost, cost]
  simp only [← mul_div_assoc, mul_neg, integral_div, integral_neg]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
