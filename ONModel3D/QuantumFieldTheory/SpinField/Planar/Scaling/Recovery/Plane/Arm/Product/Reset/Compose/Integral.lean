module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Bound
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Prod

/-! Integrate a pointwise rectangular kernel identity under the common record law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Table

open MeasureTheory ProbabilityTheory

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B]
    (D : Table C A B)

theorem unit_mul {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖z * w‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hw

theorem integrable_unit {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (.of_forall hb)

theorem integral_compare {F : C × A × B → ℂ} {G : Pair C A B → ℂ}
    (hF : Measurable F) (hG : Measurable G) (bF : ∀ z, ‖F z‖ ≤ 1) (bG : ∀ z, ‖G z‖ ≤ 1)
    (h : ∀ (c : C) (p : A × B), F (c,p) = ∫ q, G (c,p,q) ∂(D.μ c).prod (D.ν c)) :
    ∫ z, F z ∂D.law = ∫ z, G z ∂D.pairs := by
  have hf := integrable_unit D.law hF bF
  have hg := integrable_unit D.pairs hG bG
  rw [law] at hf ⊢
  rw [pairs] at hg ⊢
  rw [Measure.integral_compProd hf, Measure.integral_compProd hg]
  simp only [Kernel.prod_apply]
  refine integral_congr_ae (.of_forall fun c => ?_)
  let μ := (D.μ c).prod (D.ν c)
  change (∫ p, F (c,p) ∂μ) = ∫ p, G (c,p) ∂μ.prod μ
  rw [integral_prod (fun p : (A × B) × (A × B) => G (c,p))
    (integrable_unit (μ.prod μ) (hG.comp (measurable_const.prodMk measurable_id)) (fun p => bG (c,p)))]
  exact integral_congr_ae (.of_forall (h c))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Table
end
