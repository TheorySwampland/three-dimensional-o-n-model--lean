module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! Three operations on bounded measurable functions: reading at a measurable
place, products, and integrals over one variable. All formulas for the
response are composed of them, hence analytic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory
open Table (Map)

variable {Ω P Y : Type*} [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace Y]

/-- Read a bounded function at a measurable place and multiply it by a
bounded function. -/
def pullback (σ : P → Ω) (hσ : Measurable σ) (m : P → ℝ) (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ p, |m p| ≤ C) : Map Ω →L[ℝ] Map P :=
  LinearMap.mkContinuous
    { toFun := fun T => Table.ofBound (fun p => m p * T (σ p))
        (hm.mul ((Table.measurable T).comp hσ)) (C * ‖T‖) fun p => by
          rw [norm_mul,Real.norm_eq_abs]
          exact mul_le_mul (hb p) (Table.norm_eval_le T _) (norm_nonneg _) hC
      map_add' := fun S T => by ext p; exact mul_add _ _ _
      map_smul' := fun a T => by ext p; exact mul_left_comm _ _ _ } C fun T =>
    (Table.norm_le (mul_nonneg hC (norm_nonneg T))).mpr fun p => by
      change ‖m p * T (σ p)‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul (hb p) (Table.norm_eval_le T _) (norm_nonneg _) hC

theorem pullback_apply (σ : P → Ω) (hσ : Measurable σ) (m : P → ℝ) (hm : Measurable m) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ p, |m p| ≤ C) (T : Map Ω) (p : P) :
    pullback σ hσ m hm hC hb T p = m p * T (σ p) := rfl

theorem pullback_norm (σ : P → Ω) (hσ : Measurable σ) (m : P → ℝ) (hm : Measurable m) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ p, |m p| ≤ C) : ‖pullback σ hσ m hm hC hb‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- The product of two bounded functions. -/
def times : Map P →L[ℝ] Map P →L[ℝ] Map P :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun S T : Map P => Table.ofBound (fun p => S p * T p)
        ((Table.measurable S).mul (Table.measurable T)) (‖S‖ * ‖T‖) fun p => by
          rw [norm_mul]
          exact mul_le_mul (Table.norm_eval_le S p) (Table.norm_eval_le T p) (norm_nonneg _)
            (norm_nonneg _))
      (fun _ _ _ => by ext p; exact add_mul _ _ _) (fun _ _ _ => by ext p; exact mul_assoc _ _ _)
      (fun _ _ _ => by ext p; exact mul_add _ _ _)
      (fun _ _ _ => by ext p; exact mul_left_comm _ _ _)) 1 fun S T => by
    rw [one_mul]
    refine (Table.norm_le (mul_nonneg (norm_nonneg S) (norm_nonneg T))).mpr fun p => ?_
    change ‖S p * T p‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (Table.norm_eval_le S p) (Table.norm_eval_le T p) (norm_nonneg _)
      (norm_nonneg _)

theorem times_apply (S T : Map P) (p : P) : times S T p = S p * T p := rfl

variable {μ : Measure Y} [SFinite μ]

omit [SFinite μ] in
theorem fiber_bound {g : P × Y → ℝ} {C : ℝ} (hi : ∀ p, Integrable (fun y => g (p,y)) μ)
    (hb : ∀ p, ∫ y, |g (p,y)| ∂μ ≤ C) (F : Map (P × Y)) (p : P) :
    ‖∫ y, g (p,y) * F (p,y) ∂μ‖ ≤ C * ‖F‖ := by
  have h₁ : ∀ y, ‖g (p,y) * F (p,y)‖ ≤ |g (p,y)| * ‖F‖ := fun y => by
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Table.norm_eval_le F _) (abs_nonneg _)
  calc
    _ ≤ ∫ y, |g (p,y)| * ‖F‖ ∂μ := norm_integral_le_of_norm_le ((hi p).abs.mul_const _)
      (Filter.Eventually.of_forall h₁)
    _ = (∫ y, |g (p,y)| ∂μ) * ‖F‖ := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb p) (norm_nonneg F)

omit [SFinite μ] in
theorem fiber_integrable {g : P × Y → ℝ} (hg : Measurable g)
    (hi : ∀ p, Integrable (fun y => g (p,y)) μ) (F : Map (P × Y)) (p : P) :
    Integrable (fun y => g (p,y) * F (p,y)) μ := by
  refine ((hi p).abs.mul_const ‖F‖).mono'
    ((hg.mul (Table.measurable F)).comp measurable_prodMk_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
  change ‖g (p,y) * F (p,y)‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Table.norm_eval_le F _) (abs_nonneg _)

/-- Integrate a bounded function over one variable against a kernel. -/
def fiber (μ : Measure Y) [SFinite μ] (g : P × Y → ℝ) (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ p, Integrable (fun y => g (p,y)) μ) (hb : ∀ p, ∫ y, |g (p,y)| ∂μ ≤ C) :
    Map (P × Y) →L[ℝ] Map P :=
  LinearMap.mkContinuous
    { toFun := fun F => Table.ofBound (fun p => ∫ y, g (p,y) * F (p,y) ∂μ)
        ((hg.mul (Table.measurable F)).stronglyMeasurable.integral_prod_right').measurable
        (C * ‖F‖) (fiber_bound hi hb F)
      map_add' := fun F G => by
        ext p
        change ∫ y, g (p,y) * (F (p,y) + G (p,y)) ∂μ =
          (∫ y, g (p,y) * F (p,y) ∂μ) + ∫ y, g (p,y) * G (p,y) ∂μ
        simp only [mul_add]
        exact integral_add (fiber_integrable hg hi F p) (fiber_integrable hg hi G p)
      map_smul' := fun a F => by
        ext p
        change ∫ y, g (p,y) * (a * F (p,y)) ∂μ = a * ∫ y, g (p,y) * F (p,y) ∂μ
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_left_comm _ _ _) } C
    fun F => (Table.norm_le (mul_nonneg hC (norm_nonneg F))).mpr (fiber_bound hi hb F)

theorem fiber_apply (g : P × Y → ℝ) (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ p, Integrable (fun y => g (p,y)) μ) (hb : ∀ p, ∫ y, |g (p,y)| ∂μ ≤ C)
    (F : Map (P × Y)) (p : P) : fiber μ g hg hC hi hb F p = ∫ y, g (p,y) * F (p,y) ∂μ := rfl

theorem fiber_norm (g : P × Y → ℝ) (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ p, Integrable (fun y => g (p,y)) μ) (hb : ∀ p, ∫ y, |g (p,y)| ∂μ ≤ C) :
    ‖fiber μ g hg hC hi hb‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
