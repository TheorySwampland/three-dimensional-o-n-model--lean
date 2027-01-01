module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Sector.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Sector.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Band.Supply
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the sector propagation of a corrected template
with the unrestricted renewal. The cost of enforcing the sector
vanishes with the same spectral gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Acceleration
open Acceleration.Shift

namespace Band



variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    (a : Projection.Section (Mass X.F u) V) (b : Projection.Section (low Q Δ p) J)
    {n : ℕ} {K c : ℝ} {v : Table.Map X.F.Tone} {L : low Q Δ p ≃L[ℝ] low Q Δ p}

def deliver (n : ℕ) (v : W) (z : Point 2) : E →L[ℝ] E := (move z).comp (X.arc n v)

theorem send_high (h : Panel X n v L c K) (z : Point 2) (x : E) (hx : X.m.Q x = 0) :
    ‖deliver X n v z x‖ ≤ K * (B^n)^(-d) * ‖x‖ := h.high z x hx

def penalty (K : ℝ) (n : ℕ) :=
  K * ‖a.loss b X.m.S‖ * (((X.m.a*B^3)⁻¹)^n * (B^n)^3)

omit [FiniteDimensional ℝ J] in
theorem penalty_limit (K : ℝ) (hd : 3 < d) :
    Tendsto (penalty X a b K) atTop (𝓝 0) := by
  simpa only [mul_zero] using! (radius X hd).const_mul (K * ‖a.loss b X.m.S‖)

omit [FiniteDimensional ℝ J] in
theorem penalty_bound (h : Panel X n v L c K) (hk : 1 ≤ K) (hf : a.Fits b X.m.Q)
    {R : J ≃L[ℝ] J} (hr : ‖R.symm.toContinuousLinearMap‖ ≤ (B^n)^3) (z : Point 2) :
    ‖a.correction b X.m.S (deliver X n v z) R‖ ≤ penalty X a b K n := by
  have hB : 0 < B := X.F.ratio.property
  have hK := zero_lt_one.trans_le hk
  have hh := hf.correct (by positivity : 0 ≤ K*(B^n)^(-d)) (send_high X h z) X.m.project_S R
  refine hh.trans ((mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq ?_)
  rw [penalty,X.radius,inv_pow,← Real.rpow_mul_natCast hB.le,mul_comm d,
      Real.rpow_mul hB.le,Real.rpow_natCast,Real.rpow_neg (by positivity : 0 ≤ B^n)]
  ring

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
