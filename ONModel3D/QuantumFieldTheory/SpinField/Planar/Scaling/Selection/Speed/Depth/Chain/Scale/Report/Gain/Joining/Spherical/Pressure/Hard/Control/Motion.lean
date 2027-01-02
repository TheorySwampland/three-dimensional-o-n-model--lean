module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Spin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the genuine odd motion on the regular low projection. Everything
outside that projection receives the full high contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control

open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass)
open Spherical.Projection
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open QFTInfra.Foundation (Point)
open scoped Classical Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)
    {sp : Spectrum Q Δ} {v : Table.Map X.F.Tone}
    {T : Spherical.Projection.Carrier.Common (Mass X.F u) →L[ℝ] Spherical.Projection.Carrier.Common (Mass X.F u)}
    {C D L Z P ξ δ ε : ℝ} {z : Point 2} {n m b : ℕ}

set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096

local notation "E" => Mass X.F u
local notation "W" => Spherical.Projection.Carrier.Common E
local notation "B" => X.F.ratio.val
local notation "S" => X.m.S
local notation "A" => X.m.Q
local notation "U" => low Q Δ p
local notation "ρ" => (B^m)

def motionFee (C D : ℝ) :=
  max 1 (max (C*(1+‖S‖*‖A‖)) (C*D))

theorem motionFee.one (C D : ℝ) : 1 ≤ motionFee X C D := le_max_left ..

def Odd (sp : Spectrum Q Δ) (D : ℝ) :=
  ∀ m (x : low Q Δ p), Coordinate.spin sp p x = -x →
    ‖Acceleration.motion X.m m x‖ ≤ D*(X.F.ratio.val^m)^(-Δ)*‖x‖

theorem motion (h : Measured.Law X (N Graph) m v C z T)
    (hD : Odd X sp D) (x : W)
    (hx : Coordinate.spin sp p ((A) x.1.1) = -(A) x.1.1) :
    ‖T x‖ ≤ motionFee X C D * ((ρ)^(-d) * ‖x‖ + (ρ)^(-Δ) * ‖(A) x.1.1‖) := by
  have hc := h.nonneg
  have hρ : 0 < ρ := pow_pos X.F.ratio.property _
  let a := (A) x.1.1
  let y : W := Spherical.Projection.Carrier.pure ((S) a)
  have hy : (A) (x-y).1.1 = 0 := by
    change (A) (x.1.1 - (S) a) = 0
    rw [map_sub,X.m.project_S,sub_self]
  have hn : ‖x-y‖ ≤ (1+‖S‖*‖A‖)*‖x‖ := by
    refine (norm_sub_le x y).trans ?_
    have he : ‖y‖ = ‖(S) a‖ := Spherical.Projection.Carrier.pure_norm _
    rw [he,add_mul,one_mul,mul_assoc]
    exact add_le_add le_rfl ((S).le_opNorm_of_le ((A).le_opNorm_of_le (Spherical.Projection.Carrier.first x)))
  have h₁ : ‖T (x-y)‖ ≤ motionFee X C D * ((ρ)^(-d)*‖x‖) := by
    refine (h.high _ hy).trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_)
    refine le_trans (le_of_eq (show _ = C*(1+‖S‖*‖A‖)*((ρ)^(-d)*‖x‖) by ring)) ?_
    exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (by positivity)
  have h₂ : ‖T y‖ ≤ motionFee X C D * ((ρ)^(-Δ)*‖a‖) := by
    refine (h.low a).trans ((mul_le_mul_of_nonneg_left (hD m a hx) hc).trans ?_)
    rw [← mul_assoc,← mul_assoc,mul_assoc (C*D)]
    exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (by positivity)
  calc
    _ = ‖T (x-y) + T y‖ := by rw [← map_add,sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (mul_add ..).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control
end
