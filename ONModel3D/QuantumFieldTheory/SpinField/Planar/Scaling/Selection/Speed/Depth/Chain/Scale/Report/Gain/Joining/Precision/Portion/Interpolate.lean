module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolate two first moments without assuming the density
ratio itself has bounded higher moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion

open Finset MeasureTheory Forest
open scoped Classical

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V W : Ω → ℝ} {a b : ℝ}

private theorem pointwise {x y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z^2 ≤ x*y) :
    2*a*b*z ≤ b^2*x + a^2*y := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = (2*a*b)^2 * z^2 := mul_pow _ _ _
    _ ≤ (2*a*b)^2 * (x*y) := mul_le_mul_of_nonneg_left hz (sq_nonneg _)
    _ ≤ _ := by nlinarith only [sq_nonneg (b^2*x-a^2*y)]

theorem interpolate (ha : 0 < a) (hb : 0 < b)
    (hu : Integrable U μ) (hv : Integrable V μ) (hw : Integrable W μ)
    (hU : ∀ ω, 0 ≤ U ω) (hV : ∀ ω, 0 ≤ V ω) (hW : ∀ ω, W ω^2 ≤ U ω * V ω)
    (hu' : value μ U ≤ a^2) (hv' : value μ V ≤ b^2) : value μ W ≤ a*b := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*a*b by positivity)
  unfold value at *
  calc
    _ = ∫ ω, 2*a*b*W ω ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ ω, b^2*U ω + a^2*V ω ∂μ :=
      integral_mono (hw.const_mul _) ((hu.const_mul _).add (hv.const_mul _))
        (fun ω => pointwise ha hb (hU ω) (hV ω) (hW ω))
    _ = b^2 * (∫ ω, U ω ∂μ) + a^2 * (∫ ω, V ω ∂μ) := by
      rw [integral_add (hu.const_mul _) (hv.const_mul _),integral_const_mul,integral_const_mul]
    _ ≤ b^2*a^2 + a^2*b^2 := add_le_add (mul_le_mul_of_nonneg_left hu' (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hv' (sq_nonneg _))
    _ = _ := by ring

structure UnitTest (X : Ω → ℝ) : Prop where
  measurable : Measurable X
  nonneg : ∀ ω, 0 ≤ X ω
  upper : ∀ ω, X ω ≤ 1

theorem UnitTest.mul (hu : UnitTest U) (hv : UnitTest V) : UnitTest (U*V) :=
  ⟨hu.measurable.mul hv.measurable, fun ω => mul_nonneg (hu.nonneg ω) (hv.nonneg ω),
    fun ω => (mul_le_of_le_one_left (hv.nonneg ω) (hu.upper ω)).trans (hv.upper ω)⟩

theorem UnitTest.prod {X : ι → Ω → ℝ} (h : ∀ i, UnitTest (X i)) (s : Finset ι) :
    UnitTest (∏ i ∈ s, X i) := by
  induction s using Finset.induction with
  | empty =>
    rw [prod_empty]
    exact ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i).mul ih

theorem UnitTest.integrable [IsFiniteMeasure μ] (hu : UnitTest U) : Integrable U μ :=
  (integrable_const (1:ℝ)).mono' hu.measurable.aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (hu.nonneg ω)]; exact hu.upper ω)

theorem UnitTest.square (hu : UnitTest U) (ω : Ω) : U ω^2 ≤ U ω := by
  rw [sq]
  exact mul_le_of_le_one_right (hu.nonneg ω) (hu.upper ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion
end
