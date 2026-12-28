module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Point

/-! Bounded convergence of continuous plane readings gives norm
convergence of the weighted magnetic trials. -/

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

namespace Gibbs.Window

open Split (Mask Core Base Outer separate paste radial density rim trial readings actual)
open Cross.Plane (State value agrees)

variable {n : ℕ} (S : Mask h) (hn : h ≤ n)

theorem trial_limit {F : Observable} (hf : DependsOn F (plane 0))
    {G : ℕ → readings} {B : ℝ} (hb : ∀ n, ‖(G n).val‖ ≤ B)
    (ht : ∀ σ, Tendsto (fun n => (G n).val σ) atTop (𝓝 (F σ))) :
    Tendsto (fun n => trial h (G n).val) atTop (𝓝 (trial h F)) := by
  let v := trial h F
  let x := trial h 1
  have ht' := Split.angle_error v x G (H := F) hb (.of_forall ht)
  have hz : (∫ σ, (value v σ - F σ * value x σ)^2 ∂vacuum) = 0 := by
    refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_) (integral_zero ..)
    filter_upwards [Split.trial_value (h := h) hf] with σ hσ
    change value v σ = (⇑F * value x) σ at hσ
    rw [hσ,Pi.mul_apply,sub_self,sq,mul_zero]
  rw [hz] at ht'
  have hk := ht'.sqrt
  rw [Real.sqrt_zero] at hk
  rw [tendsto_iff_dist_tendsto_zero]
  refine hk.congr fun n => ?_
  let w := trial h (G n).val
  change _ = dist w v
  rw [dist_comm,dist_eq_norm,← Cross.Plane.embed.norm_map,map_sub]
  refine Eq.trans ?_ (Real.sqrt_sq (norm_nonneg _))
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine congrArg Real.sqrt (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_sub (Cross.Plane.embed v) (Cross.Plane.embed w),agrees v,agrees w,
    Split.trial_value (h := h) (G n).property] with σ hs hv hw he
  change value w σ = (⇑(G n).val * value x) σ at he
  rw [Real.inner_apply,hs,Pi.sub_apply,hv,hw,he,Pi.mul_apply,sq]

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
