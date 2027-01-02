module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Small
import Mathlib.Tactic.Linarith

/-! On one fixed resolution the residual controls both signed channels.
The localized first derivative uses the same low vector as the norm bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry

open Finset Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Registration (Model)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Grid.Orbit (mirror mirror_twice)
open Pressure.Convolution (Carried lift reversal reversal_lift)
open Reflected (reflect)
open Polarity (neg)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u s r δ B : ℝ}
    {n : ℕ} {A : ℝ}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {i : Finset (Cell n)}
    (T : U →L[ℝ] U) (f : Finset (Cell n) → (Cell n → U) → N Graph)

set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 150000

local notation "turn" => Orientation.low n U
local notation "σ" => Projection.bundle (fun _ : Cell n => T)
local notation "X" => (Cell n → U)
local notation "θ" => (1/(n:ℝ))

open Pressure.Geometry (active)
open Grid.Orbit (mirror_live mirror_card spatial spatial_at)
open Slot (Mass)
open Grid.Actual (enter enter_read enter_mem enter_turn enter_spin)
open Chamber (each each_at)
open Coupling (spin compatible Natural)

variable (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)
    (ha : 0 ≤ A) (b : ℕ) (p : ℝ) (k : ℕ)
local notation "W" => Spherical.Projection.Carrier.Common (Mass F' u)
local notation "fee₀" => Price.weight b p (4*k)

local notation "V₀" => store T f S P ha b p k

open Grid.Local (Depends Separate Pieces)

open Grid.Local (Budget Paid Triple)

variable {K D R C ξ₀ e : ℝ}

variable {f ha}

namespace Small

variable (a : Small ha f K δ R) (h : ∀ y, ‖T y‖ = ‖y‖)
    (hb : 1 ≤ b) (hp : 0 ≤ p) (hD : 1 ≤ D)
    (hP : ∀ j, 1 + ‖S‖*‖P j‖ ≤ D) (hK : 0 ≤ K)
    (m : Margin ha ξ₀ (charge b p k D*K) R C δ s e)
    (hn : 0 < n)

local notation "q₀" => a.differential T S P b p k
local notation "p₀" => a.paid T S P b p k h hb hp hD hP hK m

include a h hb hp hD hP hK m hn

theorem regular (J : X →L[ℝ] Body n ha (W)) :
    Reference.Tuning.Regular (fun x => J x + (V₀) x) (fun x => J + (q₀).D x) R C :=
  m.budget.regular hn (q₀) (a.pieces T S P b p k)
    ((p₀) (by linarith only [m.first,m.room,m.small]) le_rfl) J

theorem value (J : X →L[ℝ] Body n ha (W)) : ‖J 0 + (V₀) 0‖ ≤ e := by
  rw [map_zero,zero_add]
  exact m.budget.origin hn m.small (m.first.trans m.room)
    ((p₀) (le_add_of_nonneg_right m.small.le) (by linarith only [m.small,m.first,m.room]))
    m.origin

theorem initial (J : X →L[ℝ] Body n ha (W)) :
    ‖J + (q₀).D 0 - J‖ ≤ e/2 := by
  have he : J + (q₀).D 0 - J = (q₀).D 0 := by
    refine ContinuousLinearMap.ext fun y => ?_
    rw [_root_.sub_apply,_root_.add_apply,add_sub_cancel_left]
  rw [he]
  exact m.budget.initial hn (q₀) (a.pieces T S P b p k) m.small (m.first.trans m.room)
    ((p₀) (le_add_of_nonneg_right m.small.le) (by linarith only [m.small,m.first,m.room]))
    m.error

theorem located (J : X →L[ℝ] Body n ha (W)) {x : X} (hx : ‖x‖ ≤ s)
    {v : Cell n → ℝ} (hv : Local.Valid ha v) (y : X) :
    ‖(canvas n ha).change (fun _ => W) v ((J + (q₀).D x - J) y)‖ ≤
      C*s * ‖Reference.Locality.weight v y‖ := by
  rw [_root_.sub_apply,_root_.add_apply,add_sub_cancel_left]
  exact m.budget.location hn (q₀) (a.pieces T S P b p k) (m.small.trans_le m.first)
    m.room ((p₀) (by linarith only [m.small,m.first]) (by linarith only [m.small,m.first,m.room]))
    hx hv y

end Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry
end
