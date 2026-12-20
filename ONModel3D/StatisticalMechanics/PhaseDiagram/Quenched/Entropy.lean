module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Expansion
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! Finite-volume entropy inequalities, quenched.md, lines 37–49 and 72–74.
Apply Jensen under the reference tilt to the log density difference. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory Length

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {V W Y : Ω → ℝ}

theorem integral_le_logTilt (hV : Continuous V) :
    (∫ x, V x ∂μ) ≤ logTilt μ V := by
  have hi : Integrable (fun x => Real.exp (V x)) μ :=
    hV.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  apply (Real.le_log_iff_exp_le (integral_exp_pos hi)).mpr
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all μ fun _ => Set.mem_univ _) (hV.integrable_of_hasCompactSupport (.of_compactSpace _)) hi

theorem integral_sub_le_logTilt_sub (hV : Continuous V) (hW : Continuous W) :
    (∫ x, V x - W x ∂μ.tilted W) ≤ logTilt μ V - logTilt μ W := by
  have hv : Integrable (fun x => Real.exp (V x)) μ :=
    hV.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hw : Integrable (fun x => Real.exp (W x)) μ :=
    hW.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have : IsProbabilityMeasure (μ.tilted W) := isProbabilityMeasure_tilted hw
  refine (integral_le_logTilt (μ.tilted W) (V := V - W) (hV.sub hW)).trans_eq ?_
  unfold logTilt
  rw [integral_exp_tilted W (V - W), add_sub_cancel,
    Real.log_div (integral_exp_pos hv).ne' (integral_exp_pos hw).ne']

theorem logTilt_sub_le_integral_sub (hV : Continuous V) (hW : Continuous W) :
    logTilt μ V - logTilt μ W ≤ ∫ x, V x - W x ∂μ.tilted V := by
  rw [← neg_le_neg_iff, neg_sub, ← integral_neg]
  simpa only [neg_sub] using integral_sub_le_logTilt_sub μ hW hV

theorem logTilt_sub_bounds (hV : Continuous V) (hW : Continuous W) :
    (∫ x, V x - W x ∂μ.tilted W) ≤ logTilt μ V - logTilt μ W ∧
      logTilt μ V - logTilt μ W ≤ ∫ x, V x - W x ∂μ.tilted V :=
  ⟨integral_sub_le_logTilt_sub μ hV hW, logTilt_sub_le_integral_sub μ hV hW⟩

theorem integral_tilted_le_logTilt_add_entropy (hV : Continuous V) (hY : Continuous Y) :
    (∫ x, Y x ∂μ.tilted V) ≤ logTilt μ Y + (∫ x, V x ∂μ.tilted V) - logTilt μ V := by
  have h := integral_sub_le_logTilt_sub μ hY hV
  rw [integral_sub (hY.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hV.integrable_of_hasCompactSupport (.of_compactSpace _))] at h
  linarith only [h]

theorem entropy_le_two_mul (hV : Continuous V) {B : ℝ} (hB : ∀ x, |V x| ≤ B) :
    (∫ x, V x ∂μ.tilted V) - logTilt μ V ≤ 2 * B := by
  have : IsProbabilityMeasure (μ.tilted V) := isProbabilityMeasure_tilted
    (hV.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hu : (∫ x, V x ∂μ.tilted V) ≤ B := by
    refine (integral_mono (hV.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const B) fun x => (abs_le.mp (hB x)).2).trans_eq ?_
    simp
  have hl : -B ≤ ∫ x, V x ∂μ := by
    refine le_trans (le_of_eq ?_) (integral_mono (integrable_const (-B))
      (hV.integrable_of_hasCompactSupport (.of_compactSpace _)) fun x => (abs_le.mp (hB x)).1)
    simp
  linarith only [hu, hl, integral_le_logTilt μ hV]

theorem integral_tilted_le_logTilt_add_two_mul (hV : Continuous V) (hY : Continuous Y)
    {B : ℝ} (hB : ∀ x, |V x| ≤ B) :
    (∫ x, Y x ∂μ.tilted V) ≤ logTilt μ Y + 2 * B := by
  refine (integral_tilted_le_logTilt_add_entropy μ hV hY).trans ?_
  rw [add_sub_assoc]
  exact add_le_add le_rfl (entropy_le_two_mul μ hV hB)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
