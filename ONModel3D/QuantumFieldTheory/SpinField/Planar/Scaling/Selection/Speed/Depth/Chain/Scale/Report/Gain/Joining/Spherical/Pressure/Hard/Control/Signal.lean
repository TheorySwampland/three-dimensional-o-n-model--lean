module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A recovered low charge plus the actual error at the same carrier
is enough for a uniform one-step bound. -/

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

open Network.Flow.Mark (negative)
open Network.Flow.Mark.Orbit (push)

theorem low_negative (hs : ∀ x, (A) (push negative x) = Coordinate.spin sp p ((A) x))
    (x : W) (hx : Coupling.spin x = -x) :
    Coordinate.spin sp p ((A) x.1.1) = -(A) x.1.1 := by
  have h : push negative x.1.1 = -x.1.1 := congrArg (fun y => y.1.1) hx
  rw [← hs,h,map_neg]

theorem forward (h : Measured.Law X (N Graph) m v C z T) (hD : Odd X sp D)
    (hs : ∀ x, (A) (push negative x) = Coordinate.spin sp p ((A) x))
    (hh : (b:ℝ) = X.F.ratio.val^m)
    (x : W) (hx : Coupling.spin x = -x)
    (he : ‖x‖ ≤ P*ε*scale (n*b) δ)
    (hg : ‖(A) x.1.1‖ ≤ ξ*(P*ε*scale (n*b) δ) + Z*ε*scale (n*b) δ) :
    ‖T x‖ ≤ allowance (motionFee X C D) Z P ξ b n Δ d δ ε := by
  have hp := (zero_le_one.trans (motionFee.one X C D))
  have hv := motion X h hD x (low_negative X hs x hx)
  rw [← hh] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
      (mul_le_mul_of_nonneg_left hg (by positivity))) hp)

theorem signal (t : N Graph →L[ℝ] U) (x : W) (y : N Graph)
    (h₀ : t (Spherical.Projection.Carrier.total x - y) = 0)
    (hq : ‖(A) x.1.1 - t (Spherical.Projection.Carrier.total x)‖ ≤ ξ*‖x‖)
    (he : ‖x‖ ≤ P*ε*scale (n*b) δ) (hξ : 0 ≤ ξ)
    (hy : ‖t y‖ ≤ Z*ε*scale (n*b) δ) :
    ‖(A) x.1.1‖ ≤ ξ*(P*ε*scale (n*b) δ) + Z*ε*scale (n*b) δ := by
  rw [map_sub,sub_eq_zero] at h₀
  rw [h₀] at hq
  exact (norm_le_norm_sub_add _ (t y)).trans
    (add_le_add (hq.trans (mul_le_mul_of_nonneg_left he hξ)) hy)

theorem centered (h : Coordinate.Even X) (x : W) (hx : Coupling.spin x = -x) :
    Coupling.read X x = 0 := by
  have he : Coupling.read X (Coupling.spin x) = Coupling.read X x :=
    Coordinate.reversal X h x.1.1
  rw [hx,map_neg] at he
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control
end
