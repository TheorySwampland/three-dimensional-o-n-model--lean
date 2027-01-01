module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Band.Perturb
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A compensated low trajectory at any intermediate index is
controlled by its final coordinate. This estimate pays for all
ordinary re-emissions in the spherical graph norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow Network.Flow.Slot Calibration.High
open BoundedContinuousFunction
open scoped Ring

namespace Stream

open Critical
open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)

local notation "W" => Table.Map X.F.Tone
local notation "E" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "τ" => (X.m.a*X.F.ratio.val^3)

set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open Acceleration Acceleration.Shift

local notation "L" => low Q Δ p
local notation "B" => X.F.ratio.val
variable {j n : ℕ} {v : Table.Map X.F.Tone}

theorem lower (hp : p ≤ 3) (hd : 3 < d) (hj : j ≤ n) (x : L) :
    τ^j*‖motion X.m j x‖ ≤ τ^n * ‖motion X.m n x‖ := by
  have hb : 0 < B := X.F.ratio.property
  have ht : B^3 ≤ τ := by
    rw [X.radius,← Real.rpow_natCast B 3]
    exact Real.rpow_le_rpow_of_exponent_le X.F.ratio_ge (by push_cast; exact hd.le)
  have hu := Band.iterate_cost X hp (n-j) (motion X.m j x)
  have hz : (X.m.t^(n-j)) (X.m.i (motion X.m j x)) = X.m.i (motion X.m n x) := by
    rw [motion_read,motion_read,← mul_apply_eq_comp,← pow_add,Nat.sub_add_cancel hj]
  rw [hz,X.inclusion] at hu
  have hv : (B^(n-j))^3 ≤ τ^(n-j) := by
    rw [← pow_mul,mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) ht _
  have hτ := mul_pos X.m.positive X.h.radius
  refine (mul_le_mul_of_nonneg_left (hu.trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) (pow_pos hτ j).le).trans_eq ?_
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hj]
  rfl

theorem initial (hp : p ≤ 3) (hd : 3 < d) (n : ℕ) (x : L) :
    ‖x‖ ≤ τ^n * ‖motion X.m n x‖ := by
  have hz : motion X.m 0 x = x := X.m.injective (by rw [motion_read,pow_zero]; rfl)
  simpa only [pow_zero,one_mul,hz] using lower X hp hd (Nat.zero_le n) x

theorem split {v : Table.Map X.F.Tone} (x : L) (hv : ‖X.arc j v - X.m.lift j‖ ≤ (τ⁻¹)^j) :
    ‖X.arc j v (X.m.S x)‖ ≤
      (1+X.m.gain)*(τ⁻¹)^j * (‖X.m.S‖*‖x‖) + ‖packet X.m‖ * ‖motion X.m j x‖ := by
  have ht := mul_pos X.m.positive X.h.radius
  have hg : 0 ≤ X.m.gain := norm_nonneg _
  let y := X.m.S x
  have hz := X.m.decompose y (X.m.S (motion X.m j x)) j
    (by unfold y; rw [X.m.project_S,X.m.project_S,motion_read])
  change X.m.lift j y = X.m.remnant j y + packet X.m (motion X.m j x) at hz
  have hh : ‖X.m.remnant j‖ ≤ X.m.gain * (τ⁻¹)^j :=
    residual_le X.h X.c X.m.v X.m.r X.m.positive j
  have hi := (X.arc j v - X.m.lift j).le_of_opNorm_le hv y
  rw [_root_.sub_apply] at hi
  refine (norm_le_norm_sub_add _ (X.m.lift j y)).trans ((add_le_add hi le_rfl).trans ?_)
  rw [hz]
  refine (add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add ((X.m.remnant j).le_of_opNorm_le hh y) ((packet X.m).le_opNorm _)))).trans ?_
  rw [← add_assoc,← add_mul,← one_add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (X.m.S.le_opNorm x) (by positivity)) le_rfl

end Stream


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
