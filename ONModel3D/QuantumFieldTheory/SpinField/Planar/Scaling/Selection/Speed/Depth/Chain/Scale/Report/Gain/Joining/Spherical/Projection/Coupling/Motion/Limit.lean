module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Uniform
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Baire.CompleteMetrizable

/-! Uniformly control the normalized radial sequence on the entire odd low band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Motion

open Filter
open Critical hiding halfTurn
open Network Network.Flow
open Network.Eliminate (low)
open Equator.Rigid (normalizedKernel)
open Stress.Shear.Net
open Stress.Fusion.Odd (Full)
open Stress.Fusion.Odd.Layer (normalized)
open Stress.Insertion.Radial (UnitRadius flow flow_mul flow_one)
open Stress.Multiple.Expansion (unit_pow)
open Letter.Packet.Field.Annulus.Symmetry (action halfTurn)
open Speed.Depth.Radial.Magnetic.Spin (odd_of_half)
open Calibration.High (Supply)
open scoped Classical Topology Ring

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {Q : FieldLaw 2} {Δ p B : ℝ} (s : Spectrum Q Δ)

local notation "K₀" => normalizedKernel Q
local notation "G₀" => Stress.magneticExtension (normalizedKernel Q)
local notation "U" => low Q Δ p

def oddPart (p : ℝ) : low Q Δ p →L[ℝ] low Q Δ p :=
  (2:ℝ)⁻¹ • (1 - Coordinate.spin s p)

theorem oddPart_apply (x : U) :
    oddPart s p x = (2:ℝ)⁻¹ • (x - Coordinate.spin s p x) := rfl

theorem sign (x : U) :
    action s.system s.orthogonal halfTurn (oddPart s p x).val = -(oddPart s p x).val := by
  rw [← Coordinate.spin_apply]
  change (Coordinate.spin s p (oddPart s p x)).val = (-(oddPart s p x)).val
  rw [oddPart_apply,map_smul,map_sub,Coordinate.spin_twice s p x,← neg_sub x,smul_neg]

theorem fixed (x : U) (h : Coordinate.spin s p x = -x) : oddPart s p x = x := by
  rw [oddPart_apply,h,sub_neg_eq_add,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem time (hB : 1 < B) : Tendsto (fun n : ℕ => B⁻¹^n) atTop (𝓝[>] (0:ℝ)) := by
  have hp := inv_pos.mpr (zero_lt_one.trans hB)
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hp.le (inv_lt_one_of_one_lt₀ hB),
      Eventually.of_forall fun n => pow_pos hp n⟩

theorem uniform (p : ℝ) [FiniteDimensional ℝ (low Q Δ p)]
    (hf : Full K₀ Δ) (hB : 1 < B) :
    ∃ D > (0:ℝ), ∀ n : ℕ, ∀ x : low Q Δ p, Coordinate.spin s p x = -x →
      ‖normalized G₀ Δ (B⁻¹^n) x.val‖ ≤ D * ‖x‖ := by
  let A (n : ℕ) := (normalized G₀ Δ (B⁻¹^n)).comp ((low Q Δ p).subtypeL.comp (oddPart s p))
  obtain ⟨C,hC⟩ := banach_steinhaus (g := A) fun x => by
    have hh := s.system.geometry.odd_limit hf s.positive.le
      (odd_of_half s.system s.orthogonal (sign s x))
    obtain ⟨D,hD⟩ := (hh.comp (time hB)).norm.bddAbove_range
    exact ⟨D,fun n => hD (Set.mem_range_self n)⟩
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left ..),fun n x hx => ?_⟩
  have h := (A n).le_of_opNorm_le ((hC n).trans (le_max_right (1:ℝ) _)) x
  change ‖normalized G₀ Δ (B⁻¹^n) (oddPart s p x).val‖ ≤ _ at h
  rwa [fixed s x hx] at h

end Coupling.Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
