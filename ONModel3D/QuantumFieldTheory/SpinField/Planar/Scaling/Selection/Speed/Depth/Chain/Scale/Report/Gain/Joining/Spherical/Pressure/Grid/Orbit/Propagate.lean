module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Decode

/-! The physical constraints at each depth are closed under the centered
point map and under assembly. Both forms of the transfer therefore land
in the same prescribed parent space. -/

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

structure Propagate (s : Step M E U n b ha k c D B p δ R Z H L C)
    (u : Fiber M E (n*b)) (y : Fiber M E n) : Prop where
  unit : Spherical.Projection.Carrier.total s.m.empty = M.raw (1/((n*b:ℕ):ℝ)) vacuum
  packets : s.w.Packets y.space
  center : ∀ i : Cell (n*b), ∀ z ∈ u.space {i}, Terms.centered s.m {i} z ∈ u.space {i}
  point : ∀ i : Cell (n*b), ∀ z ∈ u.space {i},
    s.w.point i z ∈ y.space {Cell.parent s.w.positive i}
  tight : ∀ i : Cell (n*b), ∀ z ∈ u.space {i},
    Carried (Reading.near M n {i}) (Spherical.Projection.Carrier.total (s.w.point i z))

namespace Propagate

variable (h : Propagate s u y)
include h

theorem single (i : Cell (n*b)) (z : W₀) (hz : z ∈ u.space {i}) :
    s.w.point i (Terms.centered s.m {i} z) ∈ y.space {Cell.parent s.w.positive i} :=
  h.point i _ (h.center i z hz)

variable {v : Body (n*b) ha (Carrier.Common E)} (hv : v ∈ u.states ha)

include hv in
theorem input (i : Cell (n*b)) : (X₁).image v (.inl {i}) ∈ u.space {i} :=
  h.center i _ (hv _ ((canvas (n*b) ha).point i))

include hv in
theorem focus (i : Cell (n*b)) :
    Carried (Reading.near M n {i}) (Spherical.Projection.Carrier.total
      (s.w.point i ((X₁).image v (.inl {i})))) :=
  h.tight i _ (h.input hv i)

include hv in
theorem original {j : Object (Cell (n*b))}
    (hj : j ∈ atoms (blocks (contact (n*b) A ha)) (active (n*b) A ha)) :
    Carried (M.Valid Cell.center σ (Cost.visible j))
      (Spherical.Projection.Carrier.total ((X₁).image v j)) :=
  Reading.atom_support s.x s.m s.he h.unit s.take v
    (fun _ hi => u.support _ _ (hv _ hi)) hj

include hv in
theorem assigned {j : Cluster (n*b)} (hj : j ∈ Draw.domain n b ha) :
    Carried (M.Valid Cell.center ρ (Draw.site s.a s.w.positive j))
      (Spherical.Projection.Carrier.total (s.q.assigned s.x s.y s.a s.m s.he v j)) :=
  y.support _ _ (s.q.assigned_mem s.x s.y s.a s.m s.he u.space y.space h.packets h.single hv hj)

variable [CompleteSpace E]

theorem carry (v : Body (n*b) ha (W₀)) (hv : v ∈ u.states ha) (hn : ‖v‖ ≤ R+R) :
    s.combine.transfer v ∈ y.states ha :=
  s.q.carry s.x s.y s.a s.m s.he u.space y.space h.packets h.single v hv hn

theorem balanced (v : Body (n*b) ha (W₀)) (hv : v ∈ u.states ha) (hn : ‖v‖ ≤ R+R) :
    Balance.mean (R₁) (R₀) s.combine.transfer v ∈ y.states ha :=
  y.preserved h.carry v hv hn

end Propagate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end
