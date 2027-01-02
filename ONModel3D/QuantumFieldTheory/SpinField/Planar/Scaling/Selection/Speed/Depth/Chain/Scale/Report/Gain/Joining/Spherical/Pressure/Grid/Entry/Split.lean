module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Internal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Principal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Regroup

/-! On the graph quotient the symmetrized residual plus the original
injection reads back as the unsplit measured component. No ordering
of marked legs is required. -/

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

open Spherical.Projection.Carrier (total)

variable (J : (Cell n → U) →L[ℝ] Body n ha (Spherical.Projection.Carrier.Common (Mass F' u)))

structure Split (ha : 0 ≤ A) (T : U →L[ℝ] U) (M : Model F)
    (hn : 0 < n) (r R : ℝ) (f : Finset (Cell n) → (Cell n → U) → N Graph) : Prop where
  valid : ∀ j ∈ active n A ha, ∀ x, Carried (M.Valid Cell.center θ j) (f j x)
  spin : ∀ j ∈ active n A ha, ∀ x, ‖x‖ ≤ R+R →
    lift M (Reading.step_pos hn) r (neg (f j (Projection.bundle (fun _ : Cell n => T) x))) = lift M (Reading.step_pos hn) r (f j x)
  mirrored : ∀ j ∈ active n A ha, ∀ x, ‖x‖ ≤ R+R →
    lift M (Reading.step_pos hn) r (reflect (f (mirror j) ((turn) x))) =
      lift M (Reading.step_pos hn) r (f j x)
  empty : ∀ x, ‖x‖ ≤ R+R → lift M (Reading.step_pos hn) r (f ∅ x) = 1
  product : ∀ x, ‖x‖ ≤ R+R → ∀ v w, (Geometry.contact n A ha).Apart v w →
    lift M (Reading.step_pos hn) r (f (v ∪ w) x) =
      lift M (Reading.step_pos hn) r (f v x) * lift M (Reading.step_pos hn) r (f w x)

variable {T f ha} {hn : 0 < n} {R : ℝ} {x : Cell n → U}
local notation "L" => lift M (Reading.step_pos hn) r
local notation "f₁" => residual f ha b p k J
local notation "J₁" => principal ha b p k J
local notation "V₁" => store T (f₁) S P ha b p k
local notation "Ψ" => Grid.Orbit.Sign.action n ha (Coupling.spin (F' := F') (u := u))
local notation "Φ" => Spherical.Projection.Canvas.Reversal.isometry (spatial n ha (Mass F' u))

namespace Split

variable (q : Split ha T M hn r R f)
    (hj : ∀ y : Cell n → U,
      Grid.Orbit.Sign.action n ha (Coupling.spin (F' := F') (u := u)) (J y) =
        J (Projection.bundle (fun _ : Cell n => T) y))
    (ht : ∀ y : Cell n → U,
      (spatial n ha (Mass F' u)).isometry (J y) = J (Orientation.low n U y))
    (hi : i ∈ active n A ha) (hx : ‖x‖ ≤ R+R)

include q hi hx

include hj in
theorem residual_spin :
    (L) (neg ((f₁) i ((σ) x))) = (L) ((f₁) i x) := by
  rw [residual,residual,principal_spin T ha b p k J x hi (hj x),map_sub,
    Coupling.neg_twice,map_sub,map_sub,q.spin i hi x hx]

include ht in
theorem residual_turn :
    (L) (reflect ((f₁) (mirror i) ((turn) x))) = (L) ((f₁) i x) := by
  rw [residual,residual,principal_turn ha b p k J x hi (ht x),map_sub,
    Reflected.twice,map_sub,map_sub,q.mirrored i hi x hx]

include hj ht

theorem retained (hb : 1 ≤ b) :
    Reading.unscale M r hn b p k i (Record.coordinate i (J x + (V₁) x)) =
      (L) (f i x) := by
  have h₁ := q.residual_spin b p k J hj hi hx
  have h₂ := q.residual_spin b p k J hj (mirror_live hi) (((turn).norm_map x).le.trans hx)
  have h₃ := q.residual_turn b p k J ht hi hx
  have h₀ : Reading.unscale M r hn b p k i (Record.coordinate i (J x)) =
      (L) ((J₁) i x) := by
    rw [principal_apply,map_smul]
    rfl
  rw [map_add,map_add,h₀,unscale_store T (f₁) S P ha b p k M r hn hb hi,
    projected T (f₁) M (Reading.step_pos hn) r i x h₁ h₂ h₃,
    residual,map_sub,add_comm,sub_add_cancel]

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry
end
