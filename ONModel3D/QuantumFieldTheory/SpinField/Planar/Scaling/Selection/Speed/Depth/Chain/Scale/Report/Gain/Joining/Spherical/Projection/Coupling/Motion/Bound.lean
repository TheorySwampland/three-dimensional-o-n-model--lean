module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Motion.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.First.Dilation

/-! Transfer the normalized odd estimate to the actual finite-rank panel motion. -/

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

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "B₀" => X.F.ratio.val

theorem iterate (n : ℕ) (x : U) :
    (Acceleration.motion X.m n x).val = flow G₀ Δ (B₀⁻¹^n) x.val := by
  have ht : UnitRadius B₀⁻¹ :=
    ⟨inv_pos.mpr X.F.ratio.property,inv_le_one_of_one_le₀ X.F.ratio_ge⟩
  have hh := Acceleration.motion_read X.m n x
  rw [X.inclusion,X.dilation] at hh
  refine hh.trans ?_
  change (flow G₀ Δ B₀⁻¹ ^ n) x.val = _
  clear hh
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,flow_one X.valid.geometry.conformal X.valid.geometry.bounded]
    rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,flow_mul X.valid.geometry.conformal
      X.valid.geometry.bounded ht (unit_pow ht n),pow_succ']

theorem bound (hf : Full K₀ Δ) :
    ∃ D > (0:ℝ), ∀ n : ℕ, ∀ x : low Q Δ p, Coordinate.spin s p x = -x →
      ‖Acceleration.motion X.m n x‖ ≤ D * (X.F.ratio.val^n)^(-Δ) * ‖x‖ := by
  obtain ⟨D,hD,h⟩ := Motion.uniform s p hf X.large
  refine ⟨D,hD,fun n x hx => ?_⟩
  have hp := pow_pos X.F.ratio.property n
  have ht := h n x hx
  rw [Stress.Fusion.Odd.Layer.normalized,_root_.smul_apply,
    ← iterate X n x,norm_smul_of_nonneg
      (inv_pos.mpr (Real.rpow_pos_of_pos (pow_pos (inv_pos.mpr X.F.ratio.property) n) Δ)).le,
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos (pow_pos (inv_pos.mpr X.F.ratio.property) n) Δ),
    inv_pow,Real.inv_rpow hp.le,← Real.rpow_neg hp.le,mul_left_comm,← mul_assoc] at ht
  exact ht

end Coupling.Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
