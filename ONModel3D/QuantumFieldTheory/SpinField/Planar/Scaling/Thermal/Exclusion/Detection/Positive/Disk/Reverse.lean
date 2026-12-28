module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Majorant

/-! Recover the vacuum from a strictly positive reference by
reversing any exterior expansion of that reference. The uniform
bound on the inverse is independent of the number of labels. -/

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

namespace Gibbs.Bin

open Split (Mask Core Rim Base Outer rim separate trial readings radial density)
open Cross.Plane (State value agrees)

variable {S : Mask h} {J : Type} (b : Bin S J) (j : J)

open Positive.Cross (Space)

variable [Fintype J] (U : J → Exterior h) {u : Space} {K δ : ℝ}

theorem reverse (v : State) (hk : 0 ≤ K) (hd : 0 < δ)
    (hu : ∀ᵐ σ ∂vacuum, ‖u σ‖ ≤ K * ‖Cross.Plane.embed v σ‖) :
    dist origin (b.blend (fun j => invert hd (U j)) v) ≤
      ‖Cross.Plane.embed origin - u‖ + (K+δ⁻¹) * dist v (b.blend U origin) + K*δ := by
  let x := Cross.Plane.embed origin
  let r := Cross.Plane.embed v
  let y := Cross.Plane.embed (b.blend U origin)
  let w := Cross.Plane.embed (b.blend (fun j => invert hd (U j)) v)
  have he : ‖x-w‖ ≤ ‖x-u‖ + (K+δ⁻¹) * ‖r-y‖ + (K*δ) * ‖x‖ := by
    refine majorant (by positivity) (by positivity) ?_
    filter_upwards [Lp.coeFn_sub x w,Lp.coeFn_sub x u,Lp.coeFn_sub r y,hu,b.blend_ae U origin,
      b.blend_ae (fun j => invert hd (U j)) v] with σ h₁ h₂ h₃ h₄ h₅ h₆
    change y σ = _ at h₅
    change w σ = _ at h₆
    rw [h₁,h₂,h₃,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,h₅,h₆,Pi.mul_apply,Pi.mul_apply]
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at h₄
    exact inverse_estimate hk hd h₄ (b.sample U σ)
  have hx : ‖x‖ = 1 := (Cross.Plane.embed.norm_map _).trans origin_norm
  rw [hx,mul_one,← dist_eq_norm x w,← dist_eq_norm r y] at he
  rw [← Cross.Plane.embed.dist_map,← Cross.Plane.embed.dist_map v]
  exact he

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
