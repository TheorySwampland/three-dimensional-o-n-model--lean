module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Walk
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Window

/-! # Public avoidance in a fixed temperature row

Split the ordinary word mass at an exceptional set for the endpoint
pair. The finite volume, the ordinary walk and the infinite-volume
normalization all refer to the same inverse temperature.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Window
open NonGaussian (twoPoint)
open NonGaussian.Bridge (ordinary freeGraph ordinary_total response_nonneg)
open NonGaussian.Bridge.Prediction (observedSites misses through visits through_add)
open NonGaussian.Bridge.Trial (passed weighted average_passed passed_measurable)
open scoped ENNReal

variable {β : ℝ} {Λ : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Ω : Type} [MeasurableSpace Ω] {A : Ω → Finset Site}

omit [MeasurableSpace Ω] in
private theorem identity (hβ : 0 ≤ β) (A : Ω → Finset Site) (t : Ω) (x y : ↥Λ) :
    misses (freeGraph hβ Λ) (observedSites Λ (A t)) x y =
      passed (Bridge.Walk.clear A) (ordinary (freeGraph hβ Λ) 1 x y) t := by
  let G := freeGraph hβ Λ
  rw [← ENNReal.add_right_inj
    (NonGaussian.Bridge.Prediction.finite G (observedSites Λ (A t)) x y).1,
    through_add, ← ordinary_total G zero_le_one, through, passed, ← tsum_add]
  refine tsum_congr fun w => ?_
  have he : t ∈ Bridge.Walk.clear A w ↔ ∀ i ∈ w, i ∉ observedSites Λ (A t) := by simp [Bridge.Walk.clear]
  by_cases hw : t ∈ Bridge.Walk.clear A w
  · rw [visits,ite_eq_left (he.mp hw),Set.indicator_of_mem hw,zero_add]
  rw [visits,ite_eq_right (mt he.mpr hw),Set.indicator_of_notMem hw,add_zero]

/-- Endpoint pairs can use different exceptional sets under one public law.
The unnormalised integral works even when a two-point value vanishes. -/
theorem split (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν) (ρ : ProbabilityMeasure Ω)
    (h : ∀ x, MeasurableSet {t | x ∈ A t}) (x y : ↥Λ) (S : Set (List ↥Λ))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : (∑' w, S.indicator (ordinary (freeGraph hβ Λ) 1 x y) w) ≤
      ENNReal.ofReal a * ENNReal.ofReal (twoPoint ν (y.val-x.val)))
    (hg : ∀ w, ordinary (freeGraph hβ Λ) 1 x y w ≠ 0 → w ∉ S →
      ρ.toMeasure (Bridge.Walk.clear A w) ≤ ENNReal.ofReal b) :
    (∫ t, (misses (freeGraph hβ Λ) (observedSites Λ (A t)) x y).toReal ∂ρ.toMeasure) ≤
      (a+b) * twoPoint ν (y.val-x.val) := by
  let G := freeGraph hβ Λ
  have hr : NonGaussian.Bridge.response G 1 x y ≤ twoPoint ν (y.val-x.val) := by
    rw [free_unique hν (XY.freeState_free hβ)]
    exact Length.Arrival.response_le hβ le_rfl x y
  have hp := (response_nonneg G 1 x y).trans hr
  have hm := Bridge.Walk.measurable_clear (Λ := Λ) h
  have hv (t : Ω) := (NonGaussian.Bridge.Prediction.finite G (observedSites Λ (A t)) x y).2
  have hi : (fun t => misses (freeGraph hβ Λ) (observedSites Λ (A t)) x y) =
      passed (Bridge.Walk.clear A) (ordinary G 1 x y) := funext fun t => identity hβ A t x y
  have hm' := (passed_measurable hm (ordinary G 1 x y)).aemeasurable (μ := ρ.toMeasure)
  rw [← hi] at hm'
  rw [integral_toReal hm' (ae_of_all _ fun t => lt_top_iff_ne_top.mpr (hv t)), hi]
  rw [average_passed _ hm, ← ENNReal.toReal_ofReal (mul_nonneg (add_nonneg ha hb) hp),
    ENNReal.ofReal_mul (add_nonneg ha hb)]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  rw [ENNReal.ofReal_add ha hb, add_mul]
  have hh := ENNReal.ofReal_le_ofReal hr
  rw [← ordinary_total G zero_le_one] at hh
  refine le_trans ?_ (add_le_add he (mul_le_mul_right hh _))
  rw [← ENNReal.tsum_mul_left, ← tsum_add]
  unfold weighted
  refine tsum_le_tsum fun w => ?_
  by_cases hz : ordinary G 1 x y w = 0
  · rw [hz,mul_zero]
    exact bot_le
  by_cases hw : w ∈ S
  · rw [Set.indicator_of_mem hw]
    exact (mul_le_of_le_one_left bot_le (prob_le_one (μ := ρ.toMeasure))).trans
      (le_add_of_nonneg_right bot_le)
  exact (mul_le_mul_left (hg w hz hw) _).trans (le_add_of_nonneg_left bot_le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power
end
