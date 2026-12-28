module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Signal

/-! Bound the weak error of a finite angular preparation by the
distance to the vacuum of the trial on which it is calibrated. -/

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

variable {v x : State}

theorem bounded_test (H : Observable)
    (hv : value v =ᵐ[vacuum] fun σ => value (signal S hn) σ * (1 - value x σ)) :
    |⟪project0 H,v⟫_ℝ| ≤ ‖H‖ * dist x origin := by
  let z := origin - x
  have hm : MemLp (⇑H * value z) 2 vacuum :=
    (H.continuous.memLp_top_of_hasCompactSupport (.of_compactSpace _) vacuum).smul
      (Cross.Plane.square z)
  let w := hm.toLp _
  have hw : ⇑w =ᵐ[vacuum] ⇑H * value z := hm.coeFn_toLp
  have hb : ‖w‖ ≤ ‖H‖ * dist x origin := by
    rw [dist_comm,dist_eq_norm,← Cross.Plane.embed.norm_map]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hw,agrees z] with σ hw' hz
    rw [hw',Pi.mul_apply,norm_mul]
    exact mul_le_mul (H.norm_coe_le_norm _) (congrArg norm hz.symm).le
      (norm_nonneg _) (norm_nonneg _)
  have he : ⟪project0 H,v⟫_ℝ = ⟪w,Cross.Plane.embed (signal S hn)⟫_ℝ := by
    rw [Disk.test,L2.inner_def]
    refine integral_congr_ae ?_
    have ha := Lp.coeFn_sub (Cross.Plane.embed origin) (Cross.Plane.embed x)
    rw [← map_sub] at ha
    filter_upwards [hv,hw,agrees z,ha,agrees x,Gibbs.constant,agrees (signal S hn)]
      with σ hv' hw' hz hs hx ho hf
    rw [hv',Real.inner_apply,hw',Pi.mul_apply,← hz,hs,Pi.sub_apply,hx,ho,hf]
    ring
  rw [he]
  refine (abs_real_inner_le_norm ..).trans ?_
  rw [Cross.Plane.embed.norm_map]
  exact (mul_le_of_le_one_right (norm_nonneg _) (signal_bound S hn)).trans hb

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
