module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The measured edge shares its low motion with every
retained sector. The raw decay pays the inverse sector estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Calibration.High (Supply)
open Network.Eliminate (low)
open Network.Flow.Slot (Mass dimension)
open QFTInfra.Foundation (Point)
open Tower
open Channel
open Coordinate

namespace Measured

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)
    (s : Spectrum Q Δ) (hp : 0 ≤ p)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
variable {G V W : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : Projection.Section (Mass X.F u) V)
    (o : Projection.Section (Mass X.F u) W)
    {n m : ℕ} {c R K C : ℝ} {v : Table.Map X.F.Tone}

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    (b : Projection.Section (low Q Δ p) J) {L : J ≃L[ℝ] J}

theorem absorbs {y d : ℝ} (hy : 1 ≤ y) (hd : 3 ≤ d) :
    y^(-d)*y^3 ≤ 1 := by
  rw [← Real.rpow_natCast y 3,← Real.rpow_add (zero_lt_one.trans_le hy)]
  apply Real.rpow_le_one_of_one_le_of_nonpos hy
  push_cast
  linarith

theorem lift (h : Band.Sector X a b n v L c C) (x : J) :
    Acceleration.motion X.m n (b.push x) = b.push (L x) :=
  X.m.injective ((Acceleration.motion_read X.m _ _).trans (h.scale x).symm)

theorem inverse (h : Band.Sector X a b n v L c C) (hd : 3 < d) :
    (B^n)^(-d) * ‖L.symm.toContinuousLinearMap‖ ≤ 1 :=
  (mul_le_mul_of_nonneg_left h.inverse
    (Real.rpow_nonneg (pow_pos X.F.ratio.property _).le _)).trans
    (absorbs (one_le_pow₀ X.large.le) hd.le)

def Law (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] (n : ℕ)
    (v : Table.Map X.F.Tone) (K : ℝ) (z : Point 2)
    (D : Carrier.State E G →L[ℝ] Carrier.State E G) :=
  Carrier.Tracks X.m.Q X.m.S (Acceleration.motion X.m n) (Band.deliver X n v z)
    D K ((B^n)^(-d))

end Measured

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
