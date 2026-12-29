module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Definition
import Mathlib.MeasureTheory.Integral.Pi

/-! Integrability of the angular smear and evaluation by a continuous linear functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin

open Critical MeasureTheory QFTInfra.Foundation QFTInfra.CFT Set
open Critical.Interaction
open Stress.Shear.Net.Quadrature (tile distance)
open Uniqueness.Rank.Radial.Angular
open Uniqueness.Rank.Radial.Angular.Lattice (Angle)
open Replica.Matching (charge)

variable {n : ℕ} {g : Fin n → RealTest}

theorem integrable_round (a : Spacing) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    Integrable (fun x : Point 2 => f (round a x)) := by
  obtain ⟨R, hR⟩ := hf.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := hf.exists_bound_of_continuous f.continuous
  let D := Metric.closedBall (0 : Point 2) (R + a.val)
  have hD : Integrable (D.indicator fun _ => C) :=
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hm : AEStronglyMeasurable (fun x : Point 2 => f (round a x)) volume :=
    ((measurable_of_countable (fun v => f (Stress.position a v))).comp
      (measurable_translationSite a)).aestronglyMeasurable
  refine hD.mono' hm (.of_forall fun x => ?_)
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    exact hC _
  have hz : round a x ∉ tsupport ⇑f := by
    intro hs
    apply hx
    change x ∈ Metric.closedBall (0 : Point 2) (R + a.val)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_norm_sub_add x (round a x)).trans (by
      rw [norm_sub_rev, add_comm R]
      exact add_le_add (distance a x) (hR _ hs))
  rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hz, norm_zero]

theorem integrable_smear (a b : Spacing) (q : Fin n → Bool)
    (hg : ∀ j, HasCompactSupport ⇑(g j)) :
    Integrable (fun y : Config 2 n => (∏ j, g j (round a (y j))) • plain a b q y) := by
  have hi : Integrable (fun y : Config 2 n => ∏ j, g j (round a (y j))) :=
    Integrable.fintype_prod fun j => integrable_round a (hg j)
  have hm : Measurable (fun y : Config 2 n => tile a ∘ y) :=
    Measurable.of_eval fun j => (measurable_translationSite a).comp (measurable_pi_apply j)
  have hp : StronglyMeasurable (fun y : Config 2 n => plain a b q y) :=
    (StronglyMeasurable.of_discrete
      (f := fun x : Fin n → Site => b.val ^ n • Lattice.test (charge q x))).comp_measurable hm
  refine (hi.norm.const_mul (b.val ^ n)).mono' (hi.aestronglyMeasurable.smul hp.aestronglyMeasurable)
    (.of_forall fun y => ?_)
  rw [norm_smul, plain, norm_smul, Real.norm_of_nonneg (pow_nonneg b.property.le _)]
  calc
    _ ≤ ‖∏ j, g j (round a (y j))‖ * (b.val ^ n * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Lattice.test_norm _)
        (pow_nonneg b.property.le _)) (norm_nonneg _)
    _ = _ := by rw [mul_one, mul_comm]

theorem integral (E : Angle →L[ℝ] ℝ) (a b : Spacing) (q : Fin n → Bool)
    (hg : ∀ j, HasCompactSupport ⇑(g j)) :
    E (smear a b q g) =
      ∫ y : Config 2 n, (∏ j, g j (round a (y j))) * E (plain a b q y) := by
  rw [smear, ← E.integral_comp_comm (integrable_smear a b q hg)]
  simp only [map_smul, smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin
end
