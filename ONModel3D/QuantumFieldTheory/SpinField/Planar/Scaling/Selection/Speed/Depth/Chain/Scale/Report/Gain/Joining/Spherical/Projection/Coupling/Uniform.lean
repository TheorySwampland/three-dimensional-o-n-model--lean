module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Vacuum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Contractive radial evolution turns the two band estimates into
one uniform bound on the actual point operator. -/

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
open Mark (negative)
open Mark.Orbit (push)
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

open Projection.Carrier (pure)
open Acceleration (motion)
open QFTInfra.Foundation (Point)
open Stress.Insertion.Radial (flow_contract UnitRadius)

local notation "B" => X.F.ratio.val

variable {z : Point 2} {v : Table.Map X.F.Tone}
    {T : Carrier.Common (Mass X.F u) →L[ℝ] Carrier.Common (Mass X.F u)}
    {C : ℝ}

theorem contraction (n : ℕ) (x : U) : ‖motion X.m n x‖ ≤ ‖x‖ := by
  have ht : UnitRadius B⁻¹ :=
    ⟨inv_pos.mpr X.F.ratio.property,inv_le_one_of_one_le₀ X.F.ratio_ge⟩
  have he : ‖X.m.i (motion X.m n x)‖ ≤ ‖X.m.i x‖ := by
    rw [Acceleration.motion_read]
    induction n with
    | zero => rw [pow_zero]; exact le_rfl
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp]
      refine le_trans ?_ ih
      rw [X.dilation]
      exact flow_contract X.valid.geometry.conformal X.valid.geometry.bounded ht _
  rw [X.inclusion] at he
  exact he

def limitCost (C : ℝ) := C * (1 + (1 + ‖X.m.S‖) * ‖X.m.Q‖)

theorem nonexpanding (hd : 0 ≤ d) : (B^n)^(-d) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ X.F.ratio_ge) (neg_nonpos.mpr hd)

theorem uniform (h : Measured.Law X (N Graph) n v C z T) (hd : 0 ≤ d) :
    ‖T‖ ≤ limitCost X C := by
  have hC := h.nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold limitCost; positivity) fun y => ?_
  let a := X.m.Q y.1.1
  let x : W := pure (X.m.S a)
  have ha : ‖a‖ ≤ ‖X.m.Q‖ * ‖y‖ := X.m.Q.le_opNorm_of_le (Carrier.first y)
  have hx : ‖x‖ ≤ ‖X.m.S‖ * (‖X.m.Q‖ * ‖y‖) := by
    rw [show ‖x‖ = ‖X.m.S a‖ from Carrier.pure_norm _]
    exact X.m.S.le_opNorm_of_le ha
  have hl : ‖T x‖ ≤ C * (‖X.m.Q‖ * ‖y‖) :=
    (h.low a).trans (mul_le_mul_of_nonneg_left ((contraction X n a).trans ha) hC)
  have he : X.m.Q (y-x).1.1 = 0 := by
    change X.m.Q (y.1.1 - X.m.S a) = 0
    rw [map_sub,X.m.project_S,sub_self]
  have hh : ‖T (y-x)‖ ≤ C * (‖y‖ + ‖X.m.S‖ * (‖X.m.Q‖ * ‖y‖)) :=
    (h.high _ he).trans ((mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hC (nonexpanding X hd)) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le y x).trans (add_le_add le_rfl hx)) hC))
  calc
    _ = ‖T (y-x) + T x‖ := by rw [← map_add,sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hh hl
    _ = _ := by unfold limitCost; ring

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
