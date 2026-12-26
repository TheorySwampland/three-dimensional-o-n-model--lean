module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Kernel.Close
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Symmetry

/-! Move the near label to the unit sphere. The sampling neighborhoods
are measured in the supremum norm, whereas the power kernel scales with
the Euclidean radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open QFTInfra.Foundation Critical.Interaction
open NonGaussian.Harmonic.Magnetic (length)
open Collision.Ring (factor factor_antitone radius_le_two_norm)
open Cloud (Close)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ α u : ℝ} {y v w : Point 2}

theorem Setting.power_v (hs : Setting y v u α) (hΔ : 1/2 < Δ) (hU : Δ ≤ 3/4) :
    factor Δ u / 4 ≤ powerKernel Δ 0 v ∧ powerKernel Δ 0 v ≤ factor Δ u := by
  have hlo : u ≤ Critical.Interaction.radius (0-v) := by
    simpa only [zero_sub,norm_neg,hs.size] using norm_le_radius (0-v)
  have hhi : Critical.Interaction.radius (0-v) ≤ 2*u := by
    simpa only [zero_sub,norm_neg,hs.size] using radius_le_two_norm (0-v)
  have hp := hs.pos.trans_le hlo
  have hpos : 0 < Δ := by linarith only [hΔ]
  refine ⟨?_,factor_antitone hpos hs.pos hlo⟩
  have he := factor_scaled hΔ hU (by norm_num : (0:ℝ) < 1/2) (by norm_num) hp
  rw [show ((1:ℝ)/2)⁻¹ ^ 2 = 4 by norm_num] at he
  rw [div_le_iff₀' (by norm_num : (0:ℝ) < 4)]
  refine (factor_antitone hpos ?_ ?_).trans he
  · positivity
  · linarith only [hhi]

theorem power_scale (Δ : ℝ) (hu : 0 < u) (x : Point 2) :
    powerKernel Δ 0 x = factor Δ u * powerKernel Δ 0 (u⁻¹ • x) := by
  have he (p : Point 2) : radius (0 - u • p) = u * radius (0 - p) := by
    rw [show (0 - u • p : Point 2) = u • (0 - p) by rw [smul_sub,smul_zero],
      radius_eq_length,radius_eq_length,length,length,WithLp.toLp_smul,norm_smul,
      Real.norm_eq_abs,abs_of_pos hu]
  have hr := he (u⁻¹ • x)
  rw [smul_inv_smul₀ hu.ne'] at hr
  rw [powerKernel,powerKernel,hr,factor,
    Real.mul_rpow hu.le ((norm_nonneg _).trans (norm_le_radius _))]

theorem Setting.unit_scale (hs : Setting y v u α) : ‖u⁻¹ • v‖ = 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs.pos),hs.size,
    inv_mul_cancel₀ hs.pos.ne']

theorem Setting.patch_scale (hs : Setting y v u α) (hw : w ∈ (patch Δ v u α).region) :
    dist (u⁻¹ • w) (u⁻¹ • v) ≤ 2*α := by
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs.pos),
    inv_mul_le_iff₀ hs.pos,dist_comm]
  exact (hs.dist_v hw).2.trans_eq (by ring)

theorem quad_scale (h : Input ν S z μ Δ) (hu : 0 < u) {P N : List (Point 2)}
    (hi : (P ++ N).Nodup) (hp : P.length = 2) (hn : N.length = 2) :
    Spot.list ν z P N = factor Δ u ^ 2 *
      Spot.list ν z (P.map fun p => u⁻¹ • p) (N.map fun p => u⁻¹ • p) := by
  have hm : (P.map (fun p => u⁻¹ • p) ++ N.map (fun p => u⁻¹ • p)).Nodup := by
    rw [← List.map_append]
    exact hi.map (smul_right_injective _ (inv_ne_zero hu.ne'))
  have he : (u ^ (-Δ)) ^ (2+2) = factor Δ u ^ 2 := by
    rw [show 2+2 = 2*2 by decide,pow_mul,← Real.rpow_mul_natCast hu.le,Nat.cast_ofNat,
      factor,show -Δ * 2 = -2 * Δ by ring]
  simpa only [List.map_map,Function.comp_def,smul_inv_smul₀ hu.ne',List.map_id',
    List.length_map,hp,hn,he] using Spot.list_scale h ⟨u,hu⟩ hm

theorem near_scale {P X : List (Point 2)} (hu : 0 < u) (hp : Close (α*u) P X)
    {p : Point 2} (hi : p ∈ P.map fun t => u⁻¹ • t) :
    ∃ x ∈ X, dist p (u⁻¹ • x) < α := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
  have hi : i.val < X.length := hp.length_eq ▸ i.isLt
  refine ⟨X.get ⟨i.val,hi⟩,List.get_mem _ _,?_⟩
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu),inv_mul_lt_iff₀ hu,mul_comm u]
  exact List.Forall₂.get hp i.isLt hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
