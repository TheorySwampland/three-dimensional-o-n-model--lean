module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure.Aggregate

/-! Restrict the measured exchange to the labels actually surviving the occupied deletion. -/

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

def Links (d : Grid.Orbit.Step M E U n b ha k c D B p δ R Z H L C)
    (v : Grid.Body (n*b) ha (W₀)) (s : ℝ) (S : Finset (Cluster (n*b)))
    (φ : Convolution.Space M s →ₗ[ℝ] ℝ) :=
  Interpret.Exchanges (G₀) S
    (Interpret.component d.x.layer.G d.x.layer.S (((d.x.axis d.m d.he).local_fee.field (d.q.parameters d.x)).a v)
      (Interpret.first d.x.board (Grid.Reading.letter M s E d.x.width d.w.positive p D k) v))
    ((Grid.Draw.registration d.x d.y d.w d.a).original
      (Interpret.placed d.x d.y d.a d.q d.m d.he v (Grid.Reading.letter M s E d.x.width d.w.positive p D k))) φ

theorem Forward.links {v : Grid.Body (n*b) ha (W₀)} (h : Forward t d u) (hy : Grid.Orbit.Propagate d u y)
    (hv : v ∈ u.states ha) (hS : S ⊆ (S₀)) (hA : 3*M.radius ≤ A)
    (φ : Convolution.Space M s →ₗ[ℝ] ℝ)
    (hφ : Tested fun x => φ (project M s x))
    (he : ∀ i : Cell (n*b), i ∈ S.biUnion unionChild →
      ∀ L T, Matches M t i L T → ∀ P ⊆ S.biUnion unionChild, ∀ O,
        Grid.Reading.near M n P O → Grid.Reading.Far M n i P →
          φ (lift M (Grid.Reading.step_pos d.x.width) s L * vertex M s O) =
          φ (lift M (Grid.Reading.step_pos d.w.width) s T * vertex M s O)) :
    Links d v s S φ := by
  refine Grid.Reading.exchange_inside d.x d.y d.a s d.q d.m d.he v hy.unit d.take
    (fun _ hi => u.support _ _ (hv _ hi)) (hy.focus hv) hS hA φ hφ ?_
  intro i hi
  exact he i (mem_biUnion.mpr ⟨_,hi,by rw [child_singleton]; exact mem_singleton_self _⟩)
    _ _ (h.centered hy hv i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure
end
