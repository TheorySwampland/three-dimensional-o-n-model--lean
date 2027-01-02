module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tracks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Stage
import Mathlib.Tactic.Positivity

/-! A single stride-independent upper bound pays for the pressure
vacuum functional, the coordinate shear and the entire point transition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Atlas (Cell)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {F : Frame κ} {M : Model F} {K τ H : ℝ} {s : Spacing} {n b m : ℕ}
    (X : Supply κ Q Δ p d u η)

local notation "W" => Carrier.Common (Mass X.F u)
local notation "U" => low Q Δ p
local notation "E" => Mass X.F u

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Pressure.Cost (Stage)

variable (S : low Q Δ p →L[ℝ] Mass X.F u)

local notation "τ₀" => (X.m.a*X.F.ratio.val^3)

def coefficient (M : Model F) (K H : ℝ) (s : Spacing) (C : ℝ) :=
  toll X S M K τ₀ H s ^ 2 * C

def price (M : Model F) (K H : ℝ) (s : Spacing) (C : ℝ) :=
  max 1 (max (panel X S M K τ₀ H s)
    (max ‖read X‖ (limitCost X (coefficient X S M K H s C))))

variable {C D : ℝ} (hD : price X S M K H s C ≤ D)

include hD in
theorem price_one : 1 ≤ D := (le_max_left ..).trans hD

include hD in
theorem price_read : ‖read X‖ ≤ D :=
  (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hD))

include hD in
theorem price_lookup (a : Patch.Outlet M K τ₀ H s n) (hH : 0 ≤ H)
    (T : Finset (Cell n)) : 1 + ‖S‖ * ‖lookup X a T‖ ≤ D :=
  (panel_bound X S a (mul_pos X.m.positive (pow_pos X.F.ratio.property _)) hH T).trans
    ((le_max_left ..).trans ((le_max_right ..).trans hD))

include hD in
theorem price_unit {b : ℕ} {A B : ℝ} (ha : 0 ≤ A) (hb : 1 ≤ B)
    (h : Patch.Link M K (X.m.a*X.F.ratio.val^3) s n b m)
    (q : ∀ x : Cell (n*b), Patch.Station M Cell.center x H)
    (a : Patch.Outlet M K (X.m.a*X.F.ratio.val^3) H s n)
    {v : Table.Map X.F.Tone} {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ 2)
    (hS : ∀ y, X.m.Q (S y) = y) (hH : 0 ≤ H) (hd' : 0 ≤ d)
    (hp : Patch.Prepared X M K H s m v C) (hv : Slot.dimension X.o η v = δ)
    (x : Cell (n*b)) :
    ‖point X h q v δ S (lookup X (h.outlet q hδ hd)) (lookup X a) x‖ ≤
      D * (B * Real.exp (M.toll A) * 2) := by
  have ht := tracks X S h q a v hδ hd x hS hH hp hv
  have hw := uniform X ht hd'
  have hu : limitCost X (coefficient X S M K H s C) ≤ D :=
    (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hD))
  refine (hw.trans hu).trans (le_mul_of_one_le_right (zero_le_one.trans (price_one X S hD)) ?_)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hb (Real.one_le_exp (Stage.toll ha))) one_le_two

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
