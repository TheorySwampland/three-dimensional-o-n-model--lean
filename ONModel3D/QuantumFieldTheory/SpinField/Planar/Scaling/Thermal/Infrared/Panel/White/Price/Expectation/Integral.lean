module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Expectation.Expansion
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrate the subtable expansion under the independent true plan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory StatisticalMechanics
open Equator.Window.Ramp.Budget.Geometry Equator.Window.Ramp.Budget.Plan.Scale
open scoped BigOperators
variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}

theorem debit_integral_expand (K : ℝ) {i : ℕ} (hi : i ≤ t.f) :
    (∫ ω, ∑ a ∈ t.selected ω, ∫ z, t.debit K ω i a z ∂t.exits U ∂(t.law U).toMeasure) ≤
      9 * ∑ x ∈ U.image (cell t.r), t.cost i *
        ∑ S ∈ (t.debitTable U i x).powerset.erase ∅,
          ∏ p ∈ S, t.cost p.2 * t.cellFactor K i S p := by
  have he :
      (∫ ω, ∑ a ∈ t.selected ω, ∫ z, t.debit K ω i a z ∂t.exits U ∂(t.law U).toMeasure) =
        ∫ w, ∑ a ∈ t.selected w.1, t.debit K w.1 i a w.2 ∂t.plans U := by
    have hi (ω : t.Ω U) := integral_finsetSum (t.selected ω)
      (μ := t.exits U) (f := fun a z => t.debit K ω i a z) (fun _ _ => Integrable.of_finite)
    simp_rw [← hi]
    exact (integral_prod (fun w => ∑ a ∈ t.selected w.1, t.debit K w.1 i a w.2)
      (Integrable.of_finite)).symm
  rw [he]
  let F (w : t.Ω U × t.Stops U) := ∑ a ∈ t.selected w.1, t.debit K w.1 i a w.2
  let G (w : t.Ω U × t.Stops U) :=
    9 * ∑ x ∈ U.image (cell t.r), ∑ S ∈ (t.debitTable U i x).powerset.erase ∅,
      t.debitTest K U i x S w
  have hm : (∫ w, F w ∂t.plans U) ≤ ∫ w, G w ∂t.plans U :=
    integral_mono (f := F) (g := G) Integrable.of_finite Integrable.of_finite
      (fun w => t.debit_expansion K i w.1 w.2)
  refine hm.trans ?_
  dsimp only [G]
  rw [integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite), mul_sum]
  refine sum_le_sum fun S hS => ?_
  have hs := mem_powerset.mp (mem_erase.mp hS).2
  have hage (p : Site × ℕ) (hp : p ∈ S) : p.2 < i := mem_range.mp (mem_product.mp (hs hp)).2
  unfold debitTest
  rw [integral_indicator_const _ (Set.to_countable _).measurableSet,
    smul_eq_mul, prod_mul_distrib, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (t.debitEvent_le hi x S hage)
    (prod_nonneg fun p _ => t.cellFactor_nonneg K i S p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
