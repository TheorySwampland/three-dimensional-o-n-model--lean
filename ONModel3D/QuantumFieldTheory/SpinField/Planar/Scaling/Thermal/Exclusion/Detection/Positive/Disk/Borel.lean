module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Angle

/-! A bounded measurable plane multiplier controls the mass of
every exterior event uniformly over the choice of interior mask. -/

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

open Cross.Plane (State value agrees)
open CenterPlane (observed)

theorem angular_estimate (S : Mask h) (hh : 1 ≤ h) (x v : State)
    {F : Observable} (hf : DependsOn F (plane 0)) {B : ℝ} (hb : ‖F‖ ≤ B)
    (s : Set (Base S)) :
    Domination.mass (rim S hh v) s ≤
      2 * (∫ σ, (value v σ - F σ * value x σ)^2 ∂vacuum) +
        4 * B^2 * Domination.mass (rim S hh x) s := by
  have hm : MemLp (⇑F * value x) 2 vacuum :=
    (F.continuous.memLp_top_of_hasCompactSupport (.of_compactSpace _) vacuum).smul
      (Cross.Plane.square x)
  let W := hm.toLp _
  have he : ⇑W =ᵐ[vacuum] ⇑F * value x := hm.coeFn_toLp
  have hi : dist (Cross.Plane.embed v) W ^ 2 =
      ∫ σ, (value v σ - F σ * value x σ)^2 ∂vacuum := by
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Cross.Plane.embed v) W,he,agrees v] with σ hs ht hu
    rw [Real.inner_apply,hs,Pi.sub_apply,ht,hu,Pi.mul_apply,sq]
  rw [← hi]
  exact (angular_bound S hh hf he v s).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by norm_num)) (Domination.nonneg ..)))

theorem measurable_estimate (S : Mask h) (hh : 1 ≤ h) (x v : State)
    {H : SpinConfiguration 2 → ℝ} (hm : Measurable[observed 2 (plane 0)] H)
    {B : ℝ} (hb : 0 ≤ B) (he : ∀ σ, |H σ| ≤ B) (s : Set (Base S)) :
    Domination.mass (rim S hh v) s ≤
      2 * (∫ σ, (value v σ - H σ * value x σ)^2 ∂vacuum) +
        4 * B^2 * Domination.mass (rim S hh x) s := by
  obtain ⟨F,hf,ht⟩ := approximate hm hb he
  refine ge_of_tendsto (((angle_error v x F hf ht).const_mul 2).add_const _) ?_
  exact .of_forall fun n => angular_estimate S hh x v (F n).property (hf n) s

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
