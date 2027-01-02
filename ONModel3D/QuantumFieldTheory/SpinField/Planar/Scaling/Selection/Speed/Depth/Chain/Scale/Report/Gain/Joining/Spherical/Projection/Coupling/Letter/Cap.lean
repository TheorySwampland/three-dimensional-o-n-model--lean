module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Pitch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Radius
import Mathlib.Tactic.Linarith

/-! The microscopic cap remains small under either physical orientation.
Its radius is fixed by the atlas room, independently of the registration cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Letter

open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Registration (Model)
open Footprint (SeedPair)
open Atlas (Cell Resolution)
open Atlas.Column (Index)
open Mark.Orbit (push)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ₀ : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] {F : Frame κ} {M : Model F}
    {X : Supply κ Q Δ p d u η} {t : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X t} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c σ₀) (k : ℕ) (s : Resolution) (N : ℕ)

local notation "U" => low Q Δ p
local notation "I" => Index Q Δ p
local notation "Y" => Cell (s.width N)
local notation "Z" => Fin (s.count N)
local notation "R" => Micro.action sp p j.scale
local notation "L" => (Atlas.number (s.width N))

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000

open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Network.Flow.Slot (Local)
open Atlas.Column (windowRadius)
open Mixed (Graph)
open Mark (Leg word token)
open QFTInfra.Foundation (Point radius)

variable {K : ℝ} (hscale : σ₀ = (128*K)⁻¹) (g : Arm.Geometry M K)
    (l : Patch.Mesh M K (s.width N)) (i : Fin (s.count N))
    (w : Local X.F u)

local notation "ρ" => (l.pitch g)
local notation "x₀" => L i

include hscale

theorem reaches :
    Patch.Cut.Reaches M (x₀).center (mountedGraph j g l x₀ w) (s.room N) := by
  let u := Orientation.choose x₀
  let Y₀ := Footprint.realize (Anchor.cell u) ρ (Micro.shrink σ₀ j.a w.val)
  have hh : Patch.Cut.Reaches M u.center Y₀ (s.room N) := by
    intro r
    apply (j.narrow.reach_at (Anchor.cell u) w X.h.upper ρ r).trans
    rw [pitch s N hscale g l]
    change s.room N / (2*1) ≤ s.room N
    linarith only [s.room_pos N]
  change Patch.Cut.Reaches M (x₀).center (stamped x₀ Y₀) (s.room N)
  by_cases hc : (x₀).center ∈ Atlas.half
  · have hu : u = x₀ := ite_eq_left hc
    rw [stamped,ite_eq_left hc,← hu]
    exact hh
  have hu : u = (x₀).mirror := ite_eq_right hc
  rw [stamped,ite_eq_right hc]
  intro r
  have ht := hh r
  rw [hu,Cell.center_mirror] at ht
  have hd := Atlas.flip_dist ((Y₀).point r) (Atlas.flip (x₀).center)
  rw [Atlas.flip_twice] at hd
  erw [Reflected.point Y₀,Reflected.final Y₀,hd]
  exact ht

theorem cap_valid (he : K = 4*M.radius) (hw : Plain w.val) :
    M.Valid Cell.center (s.room N/M.radius) {x₀} (mountedGraph j g l x₀ w) := by
  have hv := placed_valid j g he l x₀ w hw
  refine ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,fun r => ⟨x₀,Finset.mem_singleton_self _,?_⟩⟩
  rw [mul_div_cancel₀ _ M.radius_pos.ne']
  exact reaches j s N hscale g l i w r

theorem clear :
    Patch.Cut.OpenAt M Atlas.north (mountedGraph j g l x₀ w) := by
  apply (reaches j s N hscale g l i w).openAt
  have ht := Atlas.component_dist (x₀).center (-Atlas.north) 0
  have hn : (-Atlas.north) 0 = 0 := by change -(0:ℝ) = 0; exact neg_zero
  rw [hn,sub_zero] at ht
  rw [Atlas.Resolution.room]
  linarith only [ht,(x₀).margin 0,Atlas.gap_pos (s.width_pos N)]

end Coupling.Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
