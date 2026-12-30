module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Map
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! An integrable real weight gives a normal functional by integrating
its bounded tests. Pushing this functional to a Borel family of labels
costs at most the integral of the absolute weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.N

open Filter MeasureTheory Network
open scoped Topology

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {w : Ω → ℝ} (hw : Integrable w μ)

include hw in
theorem integrable_pair (f : Table.Map Ω) : Integrable (fun x => w x * f x) μ := by
  refine (hw.abs.mul_const ‖f‖).mono'
    (hw.aestronglyMeasurable.mul (Table.measurable f).aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Table.norm_eval_le f x) (abs_nonneg _)

include hw in
theorem integral_bound (f : Table.Map Ω) :
    ‖∫ x, w x * f x ∂μ‖ ≤ (∫ x, |w x| ∂μ) * ‖f‖ := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hw.abs.mul_const ‖f‖) (.of_forall fun x => ?_)
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Table.norm_eval_le f x) (abs_nonneg _)

def integralForm : Table.Map Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, w x * f x ∂μ
      map_add' := fun f g => by
        change ∫ x, w x * (f x + g x) ∂μ = _
        simp only [mul_add]
        exact integral_add (integrable_pair hw f) (integrable_pair hw g)
      map_smul' := fun a f => by
        change ∫ x, w x * (a * f x) ∂μ = a * ∫ x, w x * f x ∂μ
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => mul_left_comm _ _ _) }
    _ (integral_bound hw)

theorem norm_integralForm_le : ‖integralForm hw‖ ≤ ∫ x, |w x| ∂μ :=
  ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => abs_nonneg _) (integral_bound hw)

theorem normal_integral : integralForm hw ∈ normal Ω := by
  intro u C hC hu ht
  have hz : Tendsto (fun n => ∫ x, w x * u n x ∂μ) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |w x| * C)
      (fun n => (integrable_pair hw (u n)).aestronglyMeasurable) (hw.abs.mul_const C)
      (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((Table.norm_eval_le _ _).trans (hu n)) (abs_nonneg _)
    · simpa only [mul_zero] using (ht x).const_mul (w x)
  rw [integral_zero] at hz
  exact hz

def density : N Ω := ⟨integralForm hw,normal_integral hw⟩

def weighted (f : Ω → Λ) (hf : Measurable f) : N Λ := reindex f hf (density hw)

theorem weighted_bound (f : Ω → Λ) (hf : Measurable f) :
    ‖weighted hw f hf‖ ≤ ∫ x, |w x| ∂μ :=
  (reindex_bound f hf (density hw)).trans (norm_integralForm_le hw)

theorem eval_weighted (f : Ω → Λ) (hf : Measurable f) (u : Table.Map Λ) :
    eval Λ (weighted hw f hf) u = ∫ x, w x * u (f x) ∂μ := by
  change ∫ x, w x * pre f hf u x ∂μ = _
  simp only [pre_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.N
end
