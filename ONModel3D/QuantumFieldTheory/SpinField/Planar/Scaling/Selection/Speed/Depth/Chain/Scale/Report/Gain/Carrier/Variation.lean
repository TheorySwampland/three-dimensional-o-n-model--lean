module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Limit.Event
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Limit.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite atomic variation and the factorized law of the endpoints of a carrier. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset MeasureTheory ProbabilityTheory
open Recovery.Layer.Band (observed separate difference_le)
open Stress.Fixed.Gap.Report (error)
open scoped Classical ProbabilityTheory

variable {Ω A B C : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSingletonClass C] [StandardBorelSpace A] [StandardBorelSpace B]
    [Nonempty A] [Nonempty B] {x : Ω → A} {z : Ω → B} {R : Ω → C}

theorem variation [Fintype A] [Fintype B] [Fintype C]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hx : Measurable x) (hz : Measurable z)
    (hR : Measurable R) :
    (∑ w : C × A × B, |(observed μ x z R).real {w} - (separate μ x z R).real {w}|) ≤
      2 * error μ x z R := by
  let P := observed μ x z R
  let Q := separate μ x z R
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hR.prodMk (hx.prodMk hz)).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure Q := by unfold Q separate; infer_instance
  let d (w : C × A × B) := P.real {w} - Q.real {w}
  let s := univ.filter fun w => 0 ≤ d w
  have hzero : (∑ w, d w) = 0 := by
    simp only [d, sum_sub_distrib, sum_measureReal_singleton, coe_univ, probReal_univ, sub_self]
  have hset : (∑ w ∈ s, d w) ≤ error μ x z R := by
    rw [show (∑ w ∈ s, d w) = P.real (s : Set (C × A × B)) - Q.real (s : Set (C × A × B)) by
      simp only [d, sum_sub_distrib, sum_measureReal_singleton]]
    exact difference_le μ hx hz hR s.finite_toSet.measurableSet
  change (∑ w, |d w|) ≤ _
  calc
    _ = ∑ w, (2 * (if 0 ≤ d w then d w else 0) - d w) := by
      refine sum_congr rfl fun w _ => ?_
      by_cases hw : 0 ≤ d w
      · rw [abs_of_nonneg hw, ite_eq_left hw]
        ring
      · rw [abs_of_neg (lt_of_not_ge hw), ite_eq_right hw]
        ring
    _ = 2 * ∑ w ∈ s, d w := by
      rw [sum_sub_distrib, ← mul_sum, hzero, sub_zero]
      simp only [s, sum_filter]
    _ ≤ _ := mul_le_mul_of_nonneg_left hset zero_le_two

/-- A row of the separated law is the product of the two joint row masses divided by its mass. -/
theorem separate_atom (μ : Measure Ω) [IsProbabilityMeasure μ] (hx : Measurable x)
    (hz : Measurable z) (hR : Measurable R) (y : C) (a : A) (b : B) :
    (separate μ x z R).real {(y, a, b)} =
      (μ.map (fun ω => (R ω, x ω))).real {(y, a)} *
        (μ.map (fun ω => (R ω, z ω))).real {(y, b)} / (μ.map R).real {y} := by
  have hx' : (μ.map (fun ω => (R ω, x ω))).real {(y, a)} =
      (condDistrib x R μ y).real {a} * (μ.map R).real {y} := by
    rw [← compProd_map_condDistrib hR.aemeasurable hx.aemeasurable, ← Set.singleton_prod_singleton,
      Recovery.Layer.Band.mass _ _ _ (measurableSet_singleton _)]
  have hz' : (μ.map (fun ω => (R ω, z ω))).real {(y, b)} =
      (condDistrib z R μ y).real {b} * (μ.map R).real {y} := by
    rw [← compProd_map_condDistrib hR.aemeasurable hz.aemeasurable, ← Set.singleton_prod_singleton,
      Recovery.Layer.Band.mass _ _ _ (measurableSet_singleton _)]
  rw [hx', hz', separate, ← Set.singleton_prod_singleton,
    Recovery.Layer.Band.mass _ _ _ (measurableSet_singleton _), Kernel.prod_apply,
    ← Set.singleton_prod_singleton, measureReal_prod_prod]
  by_cases he : (μ.map R).real {y} = 0
  · simp only [he, mul_zero, zero_div]
  exact (eq_div_iff he).mpr (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
