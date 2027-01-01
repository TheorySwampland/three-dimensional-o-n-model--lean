module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Combine the ordinary finite lift and the auxiliary stream with
the actual registered spherical transfer. Only the regular slot
is translated in the local chart. -/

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

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

open QFTInfra.Foundation (Point)

variable (P : ℕ → (κ → ℝ) →L[ℝ] G) (R : G →L[ℝ] G)
    (a b : G →L[ℝ] Line (κ → ℝ)) (z : Point 2)
    {C D J H : ℝ}

def localMap (z : Point 2) (v : W) (n : ℕ) :=
  (Shift.move z).comp (stage X v (n+1))

def transfer (v : W) (n : ℕ) : Carrier.State E G →L[ℝ] Carrier.State E G :=
  Carrier.move X.m.S (coordinate X.m) a b (localMap X z v n) (emit X P v n) R

theorem transfer_pure (x : E) :
    transfer X P R a b z v n (Carrier.pure x) =
      ((Shift.move z (X.arc (n+1) v x),emit X P v n (x,0)),0) := by
  rw [transfer,Carrier.move_single]
  change ((Shift.move z (X.arc (n+1) v x + arc X (n+1) v 0),_),_) = _
  rw [map_zero,add_zero]

def overhead (J : ℝ) := 1+‖X.m.S‖ * (‖coordinate X.m‖ * J)

theorem change_bound (ha : ‖a‖ ≤ J) :
    ‖Carrier.leave X.m.S ((coordinate X.m).comp a)‖ ≤ overhead X J ∧
    ‖Carrier.enter X.m.S ((coordinate X.m).comp a)‖ ≤ overhead X J := by
  have he := add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.opNorm_comp_le (coordinate X.m) a).trans
      (mul_le_mul_of_nonneg_left ha (norm_nonneg (coordinate X.m)))) (norm_nonneg X.m.S))
  exact ⟨(Carrier.leave_bound ..).trans he,(Carrier.enter_bound ..).trans he⟩

theorem local_bound (hw : Window X v (n+1)) (x : E) (y : Line V)
    (hy : ∀ i ≤ (0:ℤ), y i = 0) (hq : X.m.Q x + coordinate X.m y = 0) :
    ‖localMap X z v n (x,y)‖ ≤ gain X*(τ⁻¹)^(n+1)*(‖x‖+‖y‖) := by
  have hh := hw.high (n+1) le_rfl x y hy hq
  have ht := mul_pos X.m.positive X.h.radius
  refine ((Shift.move z).le_of_opNorm_le (Shift.norm_le z) _).trans ?_
  rw [one_mul,mul_comm (gain X),mul_assoc,inv_pow,le_inv_mul_iff₀ (pow_pos ht _)]
  exact hh

theorem local_low (hw : Window X v (n+1)) (x : L) :
    ‖localMap X z v n (X.m.S x,0)‖ ≤ limit X*‖motion X.m (n+1) x‖ := by
  have hh := hw.low (n+1) le_rfl x
  have ht := mul_pos X.m.positive X.h.radius
  rw [mul_left_comm] at hh
  refine ((Shift.move z).le_of_opNorm_le (Shift.norm_le z) _).trans ?_
  rw [one_mul]
  change ‖X.arc (n+1) v (X.m.S x) + arc X (n+1) v 0‖ ≤ _
  rw [map_zero,add_zero]
  exact le_of_mul_le_mul_left hh (pow_pos ht _)

end Stream


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
