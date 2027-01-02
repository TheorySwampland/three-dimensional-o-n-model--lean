module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure.Links

/-! Use the same surviving-cell exchange in either slot of the fixed spherical reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure

open Network Network.Flow Spherical
open Spherical.Atlas (Cell)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure
open Spherical.Projection.Carrier (total)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {M : Model F}
    {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {n b k : ℕ}
    {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ} {η : Wide}
    {c D B p δ R Z H L C A C₀ A₀ Δ : ℝ} {ha : 0 ≤ A} {t : Grade.Raw l book η C₀ A₀ Δ}
    {d : Grid.Orbit.Step M E U n b ha k c D B p δ R Z H L C}
    {u : Grid.Orbit.Fiber M E (n*b)} {y : Grid.Orbit.Fiber M E n}

local notation "W₀" => Spherical.Projection.Carrier.Common E
local notation "Y₀" => (d.x.axis d.m d.he)


open Grid (Cluster)
open Spherical.Pressure.Geometry (unionChild child_singleton)
open Translation.Vacuum (blocks)
open Spherical.Pressure.Convolution (project lift Localized)
open Observe (Fixed Admitted vertex)
open Letter.Period.Magnetic.Initial (Tested)
open Finset
open QFTInfra.Foundation (Point)

variable {r s U₀ q K₀ ζ : ℝ} {z : Point 2}
    {view : Lens.View F z r} {J : Mixed.Graph} {hζ : 0 < ζ}
    {S : Finset (Grid.Cluster (n*b))} {a e : Convolution.Space M s}

local notation "ℓ" => Grid.Reading.letter M s E d.x.width d.w.positive p D k
local notation "G₀" => blocks (Geometry.graph (Geometry.close n b A ha))
local notation "S₀" => Geometry.source n b A ha

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable (f : Fixed t view M J s q U₀ K₀ ζ hζ)
local notation "O₀" => f.table.pair

theorem Forward.left {v : Grid.Body (n*b) ha (W₀)} (h : Forward t d u) (hy : Grid.Orbit.Propagate d u y)
    (hv : v ∈ u.states ha) (hS : S ⊆ (S₀)) (hA : 3*M.radius ≤ A)
    (hf : Fit F) (hu : 0 < U₀)
    (hr : Room view M U₀ true J n (S.biUnion unionChild))
    (hl : Localized M s (Hold view M U₀ true J n (S.biUnion unionChild)) a)
    (ht : Localized M s (Admitted view M U₀ false J) e) :
    Links d v s S (((O₀).flip e).comp (LinearMap.mul ℝ _ a)) := by
  refine h.links hy hv hS hA (((O₀).flip e).comp (LinearMap.mul ℝ _ a)) (Folded.factor (φ := (O₀).flip e) (f.table.first e) a) ?_
  intro i hi L T hx P hp O hO hd
  exact aggregate_left f hf hu hx d.w.width d.w.scale (Grid.Reading.step_pos d.x.width)
    (Grid.Reading.step_pos d.w.width) hr hi hl ht hp hO hd

theorem Forward.right {v : Grid.Body (n*b) ha (W₀)} (h : Forward t d u) (hy : Grid.Orbit.Propagate d u y)
    (hv : v ∈ u.states ha) (hS : S ⊆ (S₀)) (hA : 3*M.radius ≤ A)
    (hf : Fit F) (hu : 0 < U₀)
    (hr : Room view M U₀ false J n (S.biUnion unionChild))
    (hl : Localized M s (Admitted view M U₀ true J) a)
    (ht : Localized M s (Hold view M U₀ false J n (S.biUnion unionChild)) e) :
    Links d v s S (((O₀) a).comp (LinearMap.mul ℝ _ e)) := by
  refine h.links hy hv hS hA (((O₀) a).comp (LinearMap.mul ℝ _ e)) (Folded.factor (φ := (O₀) a) (f.table.second a) e) ?_
  intro i hi L T hx P hp O hO hd
  exact aggregate_right f hf hu hx d.w.width d.w.scale (Grid.Reading.step_pos d.x.width)
    (Grid.Reading.step_pos d.w.width) hr hi hl ht hp hO hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure
end
