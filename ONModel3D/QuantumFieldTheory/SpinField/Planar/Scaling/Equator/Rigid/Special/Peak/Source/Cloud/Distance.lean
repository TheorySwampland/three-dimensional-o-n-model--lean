module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The fourth power of a single magnetic distance factor is
uniformly integrable on a compact box, even if its center moves
through the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

def weight (β : ℝ) (x y : Point 2) := max 1 (‖y - x‖ ^ (-β))

def inner (β : ℝ) : Point 2 → ℝ :=
  (Metric.closedBall 0 1).indicator (fun x => ‖x‖ ^ (-(4*β)))

def box (R : ℝ) : Measure (Point 2) := volume.restrict (Metric.closedBall 0 R)

instance (R : ℝ) : IsFiniteMeasure (box R) :=
  ⟨by rw [box, Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩

def amount (β R : ℝ) :=
  box R univ + ∫⁻ y, ENNReal.ofReal (inner β y)

theorem weight_one (β : ℝ) (x y : Point 2) : 1 ≤ weight β x y := le_max_left _ _

theorem weight_comm (β : ℝ) (x y : Point 2) : weight β x y = weight β y x := by
  rw [weight, weight, norm_sub_rev]

theorem weight_measurable (β : ℝ) : Measurable (Function.uncurry (weight β)) :=
  measurable_const.max ((measurable_snd.sub measurable_fst).norm.pow_const _)

variable {β : ℝ}

theorem inner_integrable (hb : β < 3 / 4) : Integrable (inner β) := by
  have he : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [inner, integrable_indicator_iff measurableSet_closedBall]
  refine LocallyIntegrable.integrableOn_isCompact ?_ (isCompact_closedBall _ _)
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 4*β) (by omega)
    (by rw [he]; push_cast; linarith only [hb]) (.of_forall fun x => ?_)
    (Measurable.aestronglyMeasurable (by fun_prop))
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]

theorem amount_finite (hb : β < 3 / 4) (R : ℝ) : amount β R ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
    ne_of_lt ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt (inner_integrable hb).2)⟩

theorem fourth (hb : 0 ≤ β) (x y : Point 2) : weight β x y ^ 4 ≤ 1 + inner β (y-x) := by
  have hn : 0 ≤ ‖y-x‖ ^ (-β) := Real.rpow_nonneg (norm_nonneg _) _
  have he : (‖y-x‖ ^ (-β)) ^ 4 = ‖y-x‖ ^ (-(4*β)) := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    push_cast
    ring_nf
  by_cases h : y-x ∈ Metric.closedBall (0 : Point 2) 1
  · rw [inner, indicator_of_mem h, weight, ← he]
    rcases le_total 1 (‖y-x‖ ^ (-β)) with h'|h'
    · rw [max_eq_right h']
      exact le_add_of_nonneg_left zero_le_one
    rw [max_eq_left h', one_pow]
    exact le_add_of_nonneg_right (by positivity)
  have hd : 1 ≤ ‖y-x‖ := le_of_not_ge (by simpa [Metric.mem_closedBall] using h)
  rw [inner, indicator_of_notMem h, weight,
    max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos hd (neg_nonpos.mpr hb)), one_pow, add_zero]

theorem weight_bound (hb : 0 ≤ β) (R : ℝ) (x : Point 2) :
    (∫⁻ y, (ENNReal.ofReal (weight β x y))^4 ∂box R) ≤ amount β R := by
  refine (lintegral_mono (g := fun y => 1 + ENNReal.ofReal (inner β (y-x))) fun y => ?_).trans ?_
  · rw [← ENNReal.ofReal_pow (zero_le_one.trans (weight_one _ _ _))]
    exact (ENNReal.ofReal_le_ofReal (fourth hb _ _)).trans
      (ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_one]))
  rw [lintegral_add_left measurable_const, lintegral_const, one_mul, amount]
  exact add_le_add le_rfl ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq
    (lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (inner β y)) x))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
