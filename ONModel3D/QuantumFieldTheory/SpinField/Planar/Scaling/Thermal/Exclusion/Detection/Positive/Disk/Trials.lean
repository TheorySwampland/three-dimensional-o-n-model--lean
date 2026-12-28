module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Raw

/-! Continuous angular multipliers on the observed plane can be
tested on a dense family weighted by the resampling insertion. -/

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
open Stiffness.Markov (stronglyMeasurable_of_dependsOn)

def readings : Submodule ℝ Observable where
  carrier := {F | DependsOn F (plane 0)}
  zero_mem' := fun _ _ _ => rfl
  add_mem' {F G} hf hg := by
    intro σ τ he
    exact congrArg₂ (· + ·) (hf he) (hg he)
  smul_mem' c _ hf := fun _ _ he => congrArg (c • ·) (hf he)

theorem dense_trials (h : ℕ) : DenseRange (fun F : readings => trial h F.val) := by
  let L := (trial h).toLinearMap.comp readings.subtype
  change Dense (L.range : Set State)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  refine detect x (weight h) (weight_pos h) fun F hf => ?_
  rw [real_inner_comm]
  exact hx (trial h F) ⟨⟨F,hf⟩,rfl⟩

theorem trial_mul {F : Observable} (hf : DependsOn F (plane 0)) (G : Observable) :
    value (trial h (F * G)) =ᵐ[vacuum] ⇑F * value (trial h G) := by
  have he : trial h (F * G) = project0 (F * (weight h * G)) := by
    change project0 (weight h * (F * G)) = _
    rw [mul_left_comm]
  rw [he]
  refine (projected _).trans ?_
  have ht := condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_of_dependsOn hf)
    (Stiffness.Markov.integrable_mul (Wall.integrable F) (weight h * G))
    (Wall.integrable (weight h * G))
  exact ht.trans ((EventuallyEq.refl _ _).mul (projected _).symm)

theorem compare_trial {F : Observable} (hf : DependsOn F (plane 0)) (G : Observable)
    {x : State} {W : Cross.Space} (he : ⇑W =ᵐ[vacuum] ⇑F * value x) :
    dist W (Cross.Plane.embed (trial h (F*G))) ≤ ‖F‖ * dist x (trial h G) := by
  rw [← Cross.Plane.embed.dist_map x (trial h G),dist_eq_norm,dist_eq_norm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub W (Cross.Plane.embed (trial h (F*G))),
    Lp.coeFn_sub (Cross.Plane.embed x) (Cross.Plane.embed (trial h G)),
    he,agrees x,agrees (trial h (F*G)),agrees (trial h G),trial_mul (h := h) hf G]
    with σ hs ht hw hx hy hz hk
  rw [hs,ht,Pi.sub_apply,Pi.sub_apply,hw,hx,hy,hz,hk,Pi.mul_apply,Pi.mul_apply,
    ← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm _) (norm_nonneg _)

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
