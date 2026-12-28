module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Multiply
import all ONModel3D.StatisticalMechanics.LayerBridge.Patch.Approximate

/-! Approximate a bounded measurable angle reading on the original
plane by continuous tests with the same bound. The squared error
is evaluated under the true vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Split

open Cross.Plane (State value)
open CenterPlane (observed observed_le dependsOn_of_observed)
open LayerBridge.Patch (exists_continuous_bounded_approx)

variable {H : SpinConfiguration 2 → ℝ} {B : ℝ}

theorem approximate (hm : Measurable[observed 2 (plane 0)] H) (hb : 0 ≤ B)
    (he : ∀ σ, |H σ| ≤ B) :
    ∃ F : ℕ → readings, (∀ n, ‖(F n).val‖ ≤ B) ∧
      ∀ᵐ σ ∂vacuum, Tendsto (fun n => (F n).val σ) atTop (𝓝 (H σ)) := by
  let τ := Classical.choice (nonempty_of_isProbabilityMeasure vacuum)
  let k := keep (plane 0) τ
  let ρ := vacuum.map k
  have : IsProbabilityMeasure ρ := ⟨by
    unfold ρ
    rw [Measure.map_apply k.continuous.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  obtain ⟨G,hG,ht⟩ := exists_continuous_bounded_approx ρ
    (hm.mono (observed_le _ _) le_rfl) hb (.of_forall he)
  let F (n : ℕ) : readings := ⟨(G n).comp k,fun _ _ h =>
    congrArg (G n) (dependsOn_keep (plane 0) τ h)⟩
  refine ⟨F,fun n => (ContinuousMap.norm_le _ hb).mpr fun σ => ?_,?_⟩
  · rw [Real.norm_eq_abs]
    exact hG n _
  filter_upwards [ae_of_ae_map k.continuous.measurable.aemeasurable ht] with σ hσ
  have hh : H (k σ) = H σ :=
    dependsOn_of_observed hm fun _ hx => keep_mem τ σ hx
  rw [← hh]
  exact hσ

theorem angle_error (v x : State) (F : ℕ → readings)
    (hf : ∀ n, ‖(F n).val‖ ≤ B)
    (ht : ∀ᵐ σ ∂vacuum, Tendsto (fun n => (F n).val σ) atTop (𝓝 (H σ))) :
    Tendsto (fun n => ∫ σ, (value v σ - (F n).val σ * value x σ)^2 ∂vacuum) atTop
      (𝓝 (∫ σ, (value v σ - H σ * value x σ)^2 ∂vacuum)) := by
  have hv := Cross.Plane.square v
  have hx := Cross.Plane.square x
  refine tendsto_integral_of_dominated_convergence
    (fun σ => 2 * value v σ ^ 2 + 2 * B ^ 2 * value x σ ^ 2)
    (fun n => (hv.aestronglyMeasurable.sub
      ((F n).val.continuous.aestronglyMeasurable.mul hx.aestronglyMeasurable)).pow 2)
    ((hv.integrable_sq.const_mul _).add (hx.integrable_sq.const_mul _))
    (fun n => .of_forall fun σ => ?_) ?_
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hu := pow_le_pow_left₀ (norm_nonneg _) (((F n).val.norm_coe_le_norm σ).trans (hf n)) 2
    rw [Real.norm_eq_abs,sq_abs] at hu
    nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (value x σ)),
      sq_nonneg (value v σ + (F n).val σ * value x σ)]
  exact ht.mono fun σ hσ => (tendsto_const_nhds.sub (hσ.mul_const (value x σ))).pow 2

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
