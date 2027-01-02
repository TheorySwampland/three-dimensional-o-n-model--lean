module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! One choice of the pressure price controls the doubled ball and the
localized first derivative on every smaller ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local

open Finset Reference Atlas Pressure.Geometry
open Spherical.Projection (Canvas height rate)
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {ξ₀ τ r B R C : ℝ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

local notation "V" => Body n ha W
local notation "X" => (Cell n → U)
local notation "read" => Record.coordinate (ha := ha) (G := W)
local notation "S" => active n A ha


variable {f : (Cell n → U) → Body n ha W}

open Filter
open scoped Topology

variable {K s e δ : ℝ}

namespace Budget

variable (h : Budget ha ξ₀ K R C) (hn : 0 < n) (p : Triple f) (hf : Pieces f)

include h

theorem positive_cost : 0 ≤ C :=
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (sq_nonneg _)).trans h.bound

omit [NormedSpace ℝ U] in
theorem reduced (hr : 0 < r) (hs : r ≤ R) (hu : Paid f K (r+r)) :
    Small f (reduce (reduce ξ₀)) (r+r) ((price ξ₀ K*(r+r))^2) :=
  fun i hi => (h.small (by positivity) (by linarith) hu i hi).relax
    (reduce_pos (reduce_pos h.sum.1)) (sq_nonneg _)

theorem payment (hr : 0 < r) :
    2*((price ξ₀ K*(r+r))^2)/r ≤ C*r := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h.bound hr.le)
  field_simp
  ring

include hn hf

theorem regular (hu : Paid f K (5*R)) (J : (Cell n → U) →L[ℝ] Body n ha W) :
    Tuning.Regular (fun x => J x + f x) (fun x => J + p.D x) R C := by
  have hr := h.radius
  have hp := price_nonneg ξ₀ h.positive
  refine Small.regular h.sum hn p hf ?_ hr zero_le_one h.fee J
  rw [show R+R+R+R+R = 5*R by ring]
  intro i hi x hx
  exact (h.small (by positivity) le_rfl hu i hi x hx).trans
    (mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) h.room)
      (pow_nonneg (level_pos h.sum.1).le _))

theorem derivative (hr : 0 < r) (hs : r ≤ R) (hu : Paid f K (r+r))
    {x : Cell n → U} (hx : ‖x‖ ≤ r) : ‖p.D x‖ ≤ C*r :=
  ((h.reduced hr hs hu).derivative h.sum hn p hf hr (sq_nonneg _) hx).trans (h.payment hr)

theorem location (hr : 0 < r) (hs : r ≤ R) (hu : Paid f K (r+r))
    {x : Cell n → U} (hx : ‖x‖ ≤ r) {u : Cell n → ℝ} (hv : Valid ha u) (y : Cell n → U) :
    ‖(canvas n ha).change (fun _ => W) u (p.D x y)‖ ≤
      C*r * ‖Locality.weight u y‖ :=
  ((h.reduced hr hs hu).location h.sum hn p hf hr (sq_nonneg _) hx hv y).trans
    (mul_le_mul_of_nonneg_right (h.payment hr) (norm_nonneg _))

end Budget

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local
end
