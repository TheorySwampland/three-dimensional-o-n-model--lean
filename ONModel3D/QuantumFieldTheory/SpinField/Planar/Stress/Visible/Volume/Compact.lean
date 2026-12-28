module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Decay
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Compact radial evolution

A cutoff at energy p gives a finite rank approximation to radial
evolution with error at most the radius to the power p.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped InnerProductSpace
open Filter
open scoped Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t : ℝ}

theorem cutoff_error (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (ht : UnitRadius t) (hp : 0 ≤ p) [FiniteDimensional ℝ (Band G Δ p)] :
    ‖flow G Δ t - (flow G Δ t).comp (Band G Δ p).starProjection‖ ≤ t^p := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg ht.1.le p) fun x => ?_
  rw [sub_apply,ContinuousLinearMap.comp_apply,← map_sub]
  refine (Multiple.Expansion.orthogonal_decay hc ho hp ht
    (Submodule.sub_starProjection_mem_orthogonal x)).trans ?_
  rw [← Submodule.starProjection_orthogonal_val]
  exact mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ _)
    (Real.rpow_nonneg ht.1.le p)

theorem flow_compact (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (hf : ∀ p : ℝ, FiniteDimensional ℝ (Band G Δ p)) (ht : 0 < t) (hu : t < 1) :
    IsCompactOperator (flow G Δ t) := by
  let _ : ∀ p : ℝ, FiniteDimensional ℝ (Band G Δ p) := hf
  let F (n : ℕ) := (flow G Δ t).comp (Band G Δ (n : ℝ)).starProjection
  have hlim : Tendsto F atTop (𝓝 (flow G Δ t)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le hu))
    intro n
    rw [dist_comm,dist_eq_norm,← Real.rpow_natCast]
    exact cutoff_error hc ho ⟨ht,hu.le⟩ (Nat.cast_nonneg n)
  refine isCompactOperator_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  let V := Band G Δ (n : ℝ)
  have hId := (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr (hf n)
  exact ((hId.comp_clm V.orthogonalProjectionOnto).clm_comp V.subtypeL).clm_comp (flow G Δ t)

theorem compact_of_estimate (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (he : Endpoint.Estimate (spin G) Δ) (ht : 0 < t) (hu : t < 1) :
    IsCompactOperator (flow G Δ t) :=
  flow_compact hc ho (finite_of_estimate hc ho he) ht hu


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end
