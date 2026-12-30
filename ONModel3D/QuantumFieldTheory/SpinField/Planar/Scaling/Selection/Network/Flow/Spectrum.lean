module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Vacuum.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! At a measured magnetic cluster the vacuum and the two magnetic points exhaust the energies zero and Δ. The odd limit and the even sector estimate suffice before selection of a unique law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical hiding halfTurn
open MeasureTheory NonGaussian Filter
open Stress (magneticExtension)
open Stress.Insertion.Radial
open Stress.Shear.Positive (vacuum)
open Stress.Fusion.Odd (Full)
open Stress.Fusion.Odd.Magnet (projection)
open Stress.Fusion.Odd.Layer (normalized eventually_unit)
open Equator.Rigid (normalizedKernel normalizedLaw Growth Measured normalized_regular)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Letter.Packet.Field.Annulus.Symmetry
open Speed.Depth.Radial.Magnetic.Spin (odd_of_half)
open scoped Topology RealInnerProductSpace

/-- Facts used to form the magnetic channels at one law. -/
structure Spectrum (Q : FieldLaw 2) (Δ : ℝ) : Prop where
  system : Letter.Packet.Field.Radial.System Q Δ
  orthogonal : Interaction.OrthogonalLaw (normalizedLaw Q)
  positive : 0 < Δ
  small : Δ < 1
  empty : ∀ x : space Q Δ, Eigen (magneticExtension (normalizedKernel Q)) Δ 0 x →
    x = ⟪x,vacuum (normalizedKernel Q) Δ⟫ • vacuum (normalizedKernel Q) Δ
  point : ∀ x : space Q Δ, Eigen (magneticExtension (normalizedKernel Q)) Δ Δ x →
    x = projection (normalizedKernel Q) Δ x

namespace Spectrum

variable {Q : FieldLaw 2} {Δ : ℝ} {ν : Collision.State}
    (s : Letter.Packet.Field.Radial.System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (ha : Physical.Sample ν (normalizedKernel Q))
    (hf : Full (normalizedKernel Q) Δ) (hΔ : 0 < Δ)

local notation "K" => normalizedKernel Q
local notation "G" => magneticExtension (normalizedKernel Q)
local notation "J" => action s ho halfTurn

private theorem square (x : space Q Δ) : J (J x) = x := by
  change (J * J) x = x
  rw [← map_mul,show halfTurn * halfTurn = 1 from rfl,map_one]
  rfl

include s ho ha hf hΔ

private theorem zero (x : space Q Δ) (hx : Eigen G Δ 0 x) :
    x = ⟪x,vacuum K Δ⟫ • vacuum K Δ := by
  have he : J (x - J x) = -(x - J x) := by rw [map_sub,square,neg_sub]
  have hl := s.geometry.odd_limit hf hΔ.le (odd_of_half s ho he)
  have ht : Tendsto (fun t : ℝ => t^Δ) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hΔ.le).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Real.zero_rpow hΔ.ne'] at h
  have hz := ht.smul hl
  rw [zero_smul] at hz
  have hzero : x - J x = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hz ?_
    filter_upwards [eventually_unit] with t ht
    rw [normalized,_root_.smul_apply,smul_inv_smul₀ (Real.rpow_pos_of_pos ht.1 Δ).ne',
      map_sub,← action_flow s ho ht,hx t ht,Real.rpow_zero,one_smul]
  exact Physical.Vacuum.simple s ho ha hΔ (by linarith only [hΔ]) hx.band
    (sub_eq_zero.mp hzero).symm

private theorem magnetic (x : space Q Δ) (hx : Eigen G Δ Δ x) : x = projection K Δ x := by
  have he : J (x + J x) = x + J x := by rw [map_add,square,add_comm]
  have hplus : Eigen G Δ Δ (x + J x) := by
    intro t ht
    rw [map_add,← action_flow s ho ht,hx t ht,map_smul,smul_add]
  have hp := Physical.Vacuum.simple s ho ha hΔ (by linarith only [hΔ]) hplus.band he
  have ht : UnitRadius (1/2) := by constructor <;> norm_num
  have hz := flow_symm s.geometry.conformal s.geometry.bounded ht (x + J x) (vacuum K Δ)
  rw [hplus _ ht,Physical.Vacuum.empty_fixed s _ ht,real_inner_smul_left,real_inner_smul_right] at hz
  have hn := (Real.rpow_lt_rpow_of_exponent_gt ht.1 (by norm_num) hΔ).ne
  rw [(mul_eq_mul_right_iff.mp hz).resolve_left hn,zero_smul] at hp
  have hodd : J x = -x := eq_neg_of_add_eq_zero_right hp
  have hl := s.geometry.odd_limit hf hΔ.le (odd_of_half s ho hodd)
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hl ?_
  filter_upwards [eventually_unit] with u hu
  rw [normalized,_root_.smul_apply,hx _ hu,inv_smul_smul₀ (Real.rpow_pos_of_pos hu.1 Δ).ne']

omit s ho ha hf hΔ in
theorem measured {S : LatticeFamily} {p : RealTest} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) :
    Spectrum Q (Equator.Law.dimension p Q) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have s := Letter.Packet.Field.Radial.of_measured hν hS hp hw hQ
  have ho := (normalized_regular hν hS hp hQ (hg.unit hν hS hp hQ)).2.1
  obtain ⟨ha⟩ := Physical.sample hν hS hp hQ s
  obtain ⟨h₁,h₂,hf⟩ := Speed.Depth.Radial.Magnetic.Spin.measured hν hS hp hw hQ
  have hΔ := (show (0:ℝ) < 1/2 by norm_num).trans h₁
  exact ⟨s,ho,hΔ,h₂.trans (by norm_num),zero s ho ha hf hΔ,magnetic s ho ha hf hΔ⟩

end Spectrum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
