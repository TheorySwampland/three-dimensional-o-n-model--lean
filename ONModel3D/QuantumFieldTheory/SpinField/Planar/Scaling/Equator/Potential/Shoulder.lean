module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Delay
import Mathlib.Tactic.Linarith

/-! The two physical delays share one radius parameter. Their exponential
mean is the coefficient of the signed radial reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open scoped ENNReal

namespace Delay

/-- Choose one of two bounded time labels with equal probability. -/
def mix (A B : Delay) : Delay where
  law := ⟨(2 : ℝ≥0∞)⁻¹ • (A.law.toMeasure + B.law.toMeasure), by
    constructor
    simp [smul_apply, ENNReal.inv_two_add_inv_two]⟩
  length := max A.length B.length
  nonneg := A.nonneg.trans (le_max_left _ _)
  support := by
    apply Measure.ae_smul_measure
    exact ae_add_measure_iff.mpr
      ⟨A.support.mono (fun _ h => ⟨h.1, h.2.trans (le_max_left _ _)⟩),
       B.support.mono (fun _ h => ⟨h.1, h.2.trans (le_max_right _ _)⟩)⟩

theorem integral_mix (A B : Delay) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ u, f u ∂(mix A B).law.toMeasure) =
      ((∫ u, f u ∂A.law.toMeasure) + (∫ u, f u ∂B.law.toMeasure)) / 2 := by
  change (∫ u, f u ∂((2 : ℝ≥0∞)⁻¹ • (A.law.toMeasure + B.law.toMeasure))) = _
  rw [integral_smul_measure, integral_add_measure (A.integrable hf) (B.integrable hf),
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem mix_average (A B : Delay) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    (mix A B).average f t = (A.average f t + B.average f t) / 2 :=
  integral_mix A B (hf.comp (continuous_const.add continuous_id))

end Delay

/-- The compact κ law used in both shoulders of a single loop. -/
structure Shoulder where
  law : ProbabilityMeasure ℝ
  support : ∀ᵐ x ∂law.toMeasure, x ∈ Icc 1 2

namespace Shoulder

variable (A : Shoulder)

private theorem log_bound {r x : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) (hx : x ∈ Icc (1 : ℝ) 2) :
    Real.log (x + r) ∈ Icc 0 (Real.log 4) := by
  have h : 1 ≤ x + r := hx.1.trans (le_add_of_nonneg_right hr.1)
  exact ⟨Real.log_nonneg h, Real.log_le_log (zero_lt_one.trans_le h) (by linarith [hx.2, hr.2])⟩

/-- A radius shift by r in the units of the central disk. -/
def delayAt (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 2) : Delay where
  law := A.law.map (fun x => Real.log (x + r))
  length := Real.log 4
  nonneg := Real.log_nonneg (by norm_num)
  support := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (by fun_prop) measurableSet_Icc).mpr (A.support.mono fun _ h => log_bound hr h)

/-- Equal mixture of the two logarithmic displacements. -/
def delay : Delay :=
  Delay.mix (A.delayAt 0 ⟨le_rfl, zero_le_two⟩) (A.delayAt 2 ⟨zero_le_two, le_rfl⟩)

theorem average {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    A.delay.average f s =
      ((∫ x, f (s + Real.log x) ∂A.law.toMeasure) +
       (∫ x, f (s + Real.log (x + 2)) ∂A.law.toMeasure)) / 2 := by
  have hc : Continuous (fun y => f (s + y)) := hf.comp (continuous_const.add continuous_id)
  rw [delay, Delay.mix_average _ _ hf]
  simp only [Delay.average, delayAt, ProbabilityMeasure.toMeasure_map, add_zero]
  rw [integral_map (by fun_prop) hc.aestronglyMeasurable,
    integral_map (by fun_prop) hc.aestronglyMeasurable]

theorem coefficient : A.delay.coefficient = ∫ x, x + 1 ∂A.law.toMeasure := by
  have hi : Integrable (fun x : ℝ => x) A.law.toMeasure := by
    have hm := continuous_id'.continuousOn.integrableOn_compact
      (μ := A.law.toMeasure) (isCompact_Icc (a := (1 : ℝ)) (b := 2))
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem A.support] at hm
  have hv (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 2) :
      (A.delayAt r hr).coefficient = (∫ x, x ∂A.law.toMeasure) + r := by
    rw [Delay.coefficient, delayAt, ProbabilityMeasure.toMeasure_map,
      integral_map (by fun_prop) Real.continuous_exp.aestronglyMeasurable]
    have he : (fun x : ℝ => Real.exp (Real.log (x + r))) =ᵐ[A.law.toMeasure] fun x => x + r :=
      A.support.mono fun _ h => Real.exp_log
        (zero_lt_one.trans_le (h.1.trans (le_add_of_nonneg_right hr.1)))
    rw [integral_congr_ae he, integral_add hi (integrable_const r)]
    simp
  change (∫ x, Real.exp x ∂(Delay.mix (A.delayAt 0 ⟨le_rfl, zero_le_two⟩)
    (A.delayAt 2 ⟨zero_le_two, le_rfl⟩)).law.toMeasure) = _
  rw [Delay.integral_mix _ _ Real.continuous_exp]
  change ((A.delayAt 0 ⟨le_rfl, zero_le_two⟩).coefficient +
    (A.delayAt 2 ⟨zero_le_two, le_rfl⟩).coefficient) / 2 = _
  rw [hv, hv]
  rw [integral_add hi (integrable_const 1)]
  simp
  ring

end Shoulder

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
