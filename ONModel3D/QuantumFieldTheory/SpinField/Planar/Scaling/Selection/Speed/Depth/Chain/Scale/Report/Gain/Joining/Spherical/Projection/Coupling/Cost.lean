module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Plate
import Mathlib.Tactic.Positivity

/-! The norms of both changes of coordinates are bounded before
choosing the stride or the neighborhood of the measured sheet. -/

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
set_option maxHeartbeats 1600000
open Projection.Carrier (enter leave)

variable (S : low Q Δ p →L[ℝ] Mass X.F u)
    (a : Patch.Outlet M K τ H s n) (i : Cell n)

def panel (M : Model F) (K τ H : ℝ) (s : Spacing) :=
  1 + ‖S‖ * (‖Stream.coordinate X.m‖ * Patch.capCost M K τ H s)

def toll (M : Model F) (K τ H : ℝ) (s : Spacing) :=
  panel X X.m.S M K τ H s * panel X S M K τ H s

variable (hτ : 0 < τ) (hH : 0 ≤ H)

include hτ hH in
theorem panel_one : 1 ≤ panel X S M K τ H s := by
  have hc : 0 ≤ Patch.capCost M K τ H s :=
    mul_nonneg (Patch.ceiling_nonneg _ _ _ hH)
      (tsum_nonneg fun j => (Arm.budget_pos M hτ j).le)
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg (by positivity) hc))

include hτ hH in
theorem toll_one : 1 ≤ toll X S M K τ H s :=
  one_le_mul_of_one_le_of_one_le (panel_one X X.m.S hτ hH) (panel_one X S hτ hH)

include hτ hH in
theorem panel_bound (T : Finset (Cell n)) :
    1 + ‖S‖ * ‖lookup X a T‖ ≤ panel X S M K τ H s :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (lookup_bound X a hτ hH T) (by positivity))

theorem plate_bound :
    1 + ‖X.m.S‖ * ‖plate X a i‖ ≤ panel X X.m.S M K τ H s :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (((Stream.coordinate X.m).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (a.bound _) (by positivity))) (by positivity))

include hτ hH in
theorem slide_bound (y : W) :
    ‖slide X S a i y‖ ≤ toll X S M K τ H s * ‖y‖ := by
  rw [slide,ContinuousLinearMap.comp_apply,toll,mul_assoc]
  have he := (Carrier.enter_bound X.m.S (plate X a i)).trans (plate_bound X a i)
  refine ((enter X.m.S (plate X a i)).le_of_opNorm_le he (toFace S (lookup X a) i y)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (panel_one X X.m.S hτ hH))
  rw [toFace,ContinuousLinearMap.comp_apply,orient_norm]
  have hl := (Carrier.leave_bound S (lookup X a {i})).trans (panel_bound X S a hτ hH {i})
  exact (leave S (lookup X a {i})).le_of_opNorm_le hl y

include hτ hH in
theorem recover_bound (y : W) :
    ‖recover X S a i y‖ ≤ toll X S M K τ H s * ‖y‖ := by
  rw [recover,ContinuousLinearMap.comp_apply,fromFace,ContinuousLinearMap.comp_apply,
    toll,mul_comm (panel X X.m.S ..),mul_assoc]
  have he := (Carrier.enter_bound S (lookup X a {i})).trans (panel_bound X S a hτ hH {i})
  refine ((enter S (lookup X a {i})).le_of_opNorm_le he
    (orient i (leave X.m.S (plate X a i) y))).trans ?_
  rw [orient_norm]
  have hl := (Carrier.leave_bound X.m.S (plate X a i)).trans (plate_bound X a i)
  exact mul_le_mul_of_nonneg_left ((leave X.m.S (plate X a i)).le_of_opNorm_le hl y)
    (zero_le_one.trans (panel_one X S hτ hH))

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
