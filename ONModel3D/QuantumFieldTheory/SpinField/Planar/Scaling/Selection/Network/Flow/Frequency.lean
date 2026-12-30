module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy.Projection
import Mathlib.Tactic.NormNum

/-! One dilation detects exact radial energy. The orthogonal complement dies faster, and distinct energies in the finite band have distinct values at one radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical
open Stress (magneticExtension)
open Stress.Insertion.Radial
open Stress.Multiple.Expansion (modes orthogonal_decay)
open Thermal.Infrared.Energy (commute_projection)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {Δ t p B : ℝ} {x : space Q Δ}
    (s : Letter.Packet.Field.Radial.System Q Δ)
local notation "G" => magneticExtension (normalizedKernel Q)

include s

private theorem band_of_scale (ht : UnitRadius t) (ht' : t < 1) (hp : p < 44)
    (h : flow G Δ t x = t^p • x) : x ∈ Band G Δ 44 := by
  have := s.finite 44
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  let W := Band G Δ 44
  have hW := band_invariant hc hb ht 44
  have he : flow G Δ t (x - W.starProjection x) = t^p • (x - W.starProjection x) := by
    rw [map_sub,← commute_projection _ _ (flow_symm hc hb ht) hW hW,h,map_smul,smul_sub]
  have hd := orthogonal_decay hc hb (by norm_num : (0:ℝ) ≤ 44) ht
    (W.sub_starProjection_mem_orthogonal x)
  rw [he,norm_smul_of_nonneg (Real.rpow_nonneg ht.1.le _)] at hd
  have hz : x - W.starProjection x = 0 := by
    by_contra hn
    exact hd.not_gt (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_gt ht.1 ht' hp)
      (norm_pos_iff.mpr hn))
  exact (sub_eq_zero.mp hz).symm ▸ W.starProjection_apply_mem x

theorem eigen_of_scale (ht : UnitRadius t) (ht' : t < 1) (hp : p < 44)
    (h : flow G Δ t x = t^p • x) : Eigen G Δ p x := by
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  let m := modes hc hb (s.finite 44)
  let y : Band G Δ 44 := ⟨x,band_of_scale s ht ht' hp h⟩
  have hy : x = ∑ i, ⟪m.basis i,y⟫_ℝ • (m.basis i).val := by
    have hh := congrArg (Band G Δ 44).subtype (m.basis.sum_repr' y)
    rw [map_sum] at hh
    simp only [map_smul] at hh
    exact hh.symm
  intro u hu
  rw [hy,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : m.degree i = p
  · rw [map_smul,m.law i u hu,he,smul_comm]
  have hi := flow_symm hc hb ht (m.basis i).val x
  rw [m.law i t ht,h,real_inner_smul_left,real_inner_smul_right] at hi
  have hn : t^(m.degree i) ≠ t^p :=
    fun eq => he ((Real.rpow_right_inj ht.1 ht'.ne).mp eq)
  have hz : ⟪m.basis i,y⟫_ℝ = 0 := (mul_eq_mul_right_iff.mp hi).resolve_left hn
  rw [hz,zero_smul,map_zero,smul_zero]

theorem radial_fixed_iff (hB : 1 < B) (hp : p < 44) :
    B^p • radial (normalizedKernel Q) Δ B x = x ↔ Eigen G Δ p x := by
  have hb := one_pos.trans hB
  have ht' := inv_lt_one_of_one_lt₀ hB
  have ht : UnitRadius B⁻¹ := ⟨inv_pos.mpr hb,ht'.le⟩
  unfold radial
  constructor
  · intro h
    refine eigen_of_scale s ht ht' hp ?_
    conv_rhs => rw [← h]
    rw [Real.inv_rpow hb.le,inv_smul_smul₀ (Real.rpow_pos_of_pos hb p).ne']
  intro h
  rw [h _ ht,Real.inv_rpow hb.le,smul_inv_smul₀ (Real.rpow_pos_of_pos hb p).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
