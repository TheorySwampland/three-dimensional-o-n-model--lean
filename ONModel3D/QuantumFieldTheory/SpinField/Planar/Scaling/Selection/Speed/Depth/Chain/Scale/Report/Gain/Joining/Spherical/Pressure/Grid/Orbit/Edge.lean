module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection.Mean

/-! Construct the edge of the physical pressure domain, retaining the
original transfer in its exchange and the balanced one in its trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit

open Finset Atlas Pressure.Geometry
open Spherical.Projection
open Spherical.Projection.Carrier
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 120000

local notation "W₀" => Carrier.Common E
local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
open Pressure.Convolution (Carried)
local notation "Φ" => (Reflected.change (E := E) Reflected.action)

open Spherical.Projection.Registration (vacuum)
open Reference Translation.Vacuum
variable {s : Step M E U n b ha k c D B p δ R Z H L C}
    {u : Fiber M E (n*b)} {y : Fiber M E n}
local notation "X₁" => (s.x.axis s.m s.he)
local notation "R₁" => (Canvas.Reversal.isometry (spatial (n*b) ha E))
local notation "R₀" => (Canvas.Reversal.isometry (spatial n ha E))
attribute [local irreducible] Geometry.source Cost.Stage.dispatch

open Seed.Cap.Occupied
open Letter.Period.Magnetic.Initial (Tested)
open Pressure.Convolution (lift)
variable {r : ℝ} {φ : Convolution.Space M r →ₗ[ℝ] ℝ}
local notation "ℓ" => Reading.letter M r E s.x.width s.w.positive p D k
local notation "ℓ₀" => Reading.letter M r E s.y.width s.w.positive p D k

theorem Propagate.admits (h : Propagate s u y)
    {v : Body (n*b) ha (Carrier.Common E)} (hv : v ∈ u.states ha) :
    Reflection.Admits s v :=
  ⟨fun _ hj => h.original hv hj,h.focus hv,fun _ hj => h.assigned hv hj⟩

variable [CompleteSpace E] (h : Observed s u y φ) (hm : Mirrored s)
    {f : Carrier.Common E ≃ₗᵢ[ℝ] Carrier.Common E} (hp : Sign.Parity s f)

include h hm in
theorem Observed.agree (v : Body (n*b) ha (W₀)) (hv : v ∈ u.states ha) (hn : ‖v‖ ≤ R+R) :
    s.y.layer.Z (Balance.mean (R₁) (R₀) s.combine.transfer v) =
      s.y.layer.Z (s.combine.transfer v) := by
  refine h.right.congr fun _ hj => ?_
  exact Reflection.mean_value hm r h.room (h.toPropagate.admits hv)
    (h.toPropagate.admits (u.reflected hv)) hn hj

variable (hc : ∀ x, s.x.sign ((spatial (n*b) ha E).isometry x) =
      (spatial (n*b) ha E).isometry (s.x.sign x))
    (hd : ∀ x, s.y.sign ((spatial n ha E).isometry x) =
      (spatial n ha E).isometry (s.y.sign x))

def Observed.edge (h : Observed s u y φ) (hm : Mirrored s)
    (hp : Sign.Parity s f) (hl : ‖s.combine.first‖ ≤ L-1) :
    Balance.Edge (u.slice s.x hc) (y.slice s.y hd) R C L where
  step := s.combine
  symmetric := hp.symmetric
  raw := s.q.paired_raw s.x s.y s.a s.m s.he
  linear := hl
  carry := h.toPropagate.carry
  exchange := h.exchange
  decode := h.decode
  derivative := hm.derivative
  balanced := h.toPropagate.balanced
  agree := h.agree hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end
