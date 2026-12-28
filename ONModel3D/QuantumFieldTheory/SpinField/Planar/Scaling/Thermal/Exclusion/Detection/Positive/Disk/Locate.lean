module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Excess
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Boundary

/-! A continuous trial detects its positive excess entirely on
the corresponding exceedance event in the observed plane. -/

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

namespace Gibbs

open Split (Mask Core Base Outer separate paste radial density rim trial readings)

variable (S : Mask h)

open Cross.Plane (State value agrees)
open Disk.Cone (part part_ae)

theorem part_dist {s : Set (SpinConfiguration 2)} (hs : MeasurableSet s) (x : State)
    {ε : ℝ} (he : 0 ≤ ε) (hm : vacuum.real s ≤ ε^2) :
    ‖part hs (Cross.Plane.embed x)‖ ≤ dist x origin + ε := by
  let a := Cross.Plane.embed x
  let b := Cross.Plane.embed origin
  have hh : ‖part hs a - part hs b‖ ≤ ‖a-b‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (part hs a) (part hs b),Lp.coeFn_sub a b,
      part_ae hs a,part_ae hs b] with σ ht hu ha hb
    rw [ht,hu,Pi.sub_apply,Pi.sub_apply,ha,hb]
    by_cases hc : σ ∈ s <;> simp [hc]
  have hv : ‖part hs b‖ ≤ ε :=
    (sq_le_sq₀ (norm_nonneg _) he).mp ((part_mass hs).le.trans hm)
  rw [← Cross.Plane.embed.dist_map,dist_eq_norm]
  exact (norm_le_insert' _ (part hs b)).trans ((add_le_add hv hh).trans_eq (add_comm ..))

theorem locate (hh : 1 ≤ h) {F : Observable} (hf : DependsOn F (plane 0))
    {K : ℝ} (hk : 0 ≤ K) :
    excess S hh K (trial h F) ≤ ‖part (exceeds_open S F K).measurableSet
      (Cross.Plane.embed (trial h F))‖ := by
  let x := Cross.Plane.embed (trial h F)
  let y := Cross.Plane.embed (trial h (companion S F))
  rw [trial_excess S hh hf,map_sub,map_smul]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_posPart (x - K • y),Lp.coeFn_sub x (K • y),Lp.coeFn_smul K y,
    (agrees (trial h F)).trans (Split.trial_value hf),
    (agrees (trial h (companion S F))).trans (Split.trial_value (companion_on_plane S hf)),
    Split.trial_one h,part_ae (exceeds_open S F K).measurableSet x]
    with σ hp hs ht hx hy hv he
  change x σ = _ at hx
  change y σ = _ at hy
  rw [hp,hs,Pi.sub_apply,ht,Pi.smul_apply,smul_eq_mul,he,
    Real.norm_of_nonneg (le_max_right ..),hy,Pi.mul_apply]
  by_cases hσ : σ ∈ exceeds S F K
  · rw [Set.indicator_of_mem hσ,Real.norm_eq_abs]
    exact max_le ((sub_le_self _ (mul_nonneg hk (mul_nonneg
      (companion_nonneg S F σ) hv))).trans (le_abs_self _)) (abs_nonneg _)
  rw [Set.indicator_of_notMem hσ,norm_zero,hx,Pi.mul_apply,← mul_assoc]
  have hc : F σ ≤ K * companion S F σ := le_of_not_gt hσ
  exact max_le (sub_nonpos.mpr (mul_le_mul_of_nonneg_right hc hv)) le_rfl

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
