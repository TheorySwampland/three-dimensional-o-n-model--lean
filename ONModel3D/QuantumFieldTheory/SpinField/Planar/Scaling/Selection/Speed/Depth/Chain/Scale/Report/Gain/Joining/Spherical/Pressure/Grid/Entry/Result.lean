module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Split

/-! The physical support calculation gives the complete polynomial
by multiplying the entries on separate connected components. -/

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

include q

theorem compatible_at {a : ℝ} {η : Wide} {ρ : Critical.Spacing}
    (hc : ∀ v j, Record.coordinate j (J v) ∈ compatible M a δ η ρ S P j)
    (hi : i ∈ active n A ha) (x : X) :
    Record.coordinate i (J x + (V₁) x) ∈ compatible M a δ η ρ S P i := by
  rw [map_add]
  refine Submodule.add_mem _ (hc x i) (legal T (f₁) S P ha b p k ?_ hi x)
  exact fun j hj y => (q.valid j hj y).sub (principal_supported S P ha b p k J y (hc y j))

include hj ht

theorem partition {u₀ : Record n ha (Spherical.Projection.Carrier.Common (Mass F' u))}
    {hb : 0 < b} {D : ℝ} {φ : Convolution.Space M r →ₗ[ℝ] ℝ}
    (measure : Reading.Measures u₀ hb p D k φ) (hx : ‖x‖ ≤ R+R) :
    u₀.layer.Z (J x + (V₁) x) = ∑ v ∈ univ.powerset, φ ((L) (f v x)) :=
  measure.split _ (fun v => (L) (f v x)) (q.empty x hx) (q.product x hx)
    fun _ hi => q.retained S P b p k J hj ht hi hx hb

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry
end
