module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Mount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Deck
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! At each physical cell the microscopic dilation gives exactly the
atlas pitch. Express the actual graph in that cell's original coordinates. -/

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

include hscale in
omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem pitch : (ρ).val * σ₀ = (s.pitch N windowRadius).val := by
  have hp := g.pos
  have hn := s.width_pos N
  change K * (1/(s.width N:ℝ)) * σ₀ = 1/(2*(s.width N:ℝ))/32/(2*1)
  rw [hscale]
  field_simp
  ring

def localWord (a : Spacing) (w : Flow.Family) : Flow.Family :=
  ⟨w.1,fun r => .inl (s.localAt N i (w.2 r).pin.1,ρ * (a * (w.2 r).pin.2.1),
    (w.2 r).pin.2.2)⟩

private theorem single (p q : Atlas.Space) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (a b : Flow.Family) (h : p = q) (he : a = b) :
    Graph.single p hp a = Graph.single q hq b := by
  subst q b
  rfl

include hscale in
theorem graph :
    mountedGraph j g l x₀ w =
      Graph.single (s.normal N i) (s.normal_unit N i) (localWord s N g l i j.a w.val) := by
  let y := Micro.shrink σ₀ j.a w.val
  have hm := pitch s N hscale g l
  have hh : i ∈ s.side N ↔ (x₀).center ∈ Atlas.half := by
    simp only [Atlas.Resolution.side,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  unfold mountedGraph stamped Orientation.choose
  by_cases hi : i ∈ s.side N
  · rw [ite_eq_left (hh.mp hi),ite_eq_left (hh.mp hi)]
    refine congrArg (Graph.single (s.normal N i) (s.normal_unit N i)) ?_
    refine Sigma.ext rfl (heq_of_eq (funext fun r => ?_))
    let v := (w.val.2 r).pin
    change (Sum.inl ((ρ).val • (σ₀ • v.1) + s.offset N i,ρ * (j.a * v.2.1),v.2.2) : Item) =
      .inl (s.localAt N i v.1,ρ * (j.a * v.2.1),v.2.2)
    rw [smul_smul,hm,Atlas.Resolution.localAt,Atlas.Resolution.oriented,ite_eq_left hi]
    rfl
  have hc := mt hh.mpr hi
  rw [ite_eq_right hc,ite_eq_right hc]
  let u := Anchor.cell (x₀).mirror
  let G := (Footprint.realize u ρ y).mirror
  have hn : Atlas.flip u.pole = s.normal N i := by
    change Atlas.flip (x₀).mirror.face.normal = (x₀).face.normal
    rw [Cell.normal_mirror,Atlas.flip_twice]
  refine single (Atlas.flip u.pole) (s.normal N i)
    ((Atlas.flip_norm _).trans u.norm) _ G.word _ hn ?_
  refine Sigma.ext rfl (heq_of_eq (funext fun r => ?_))
  let v := (w.val.2 r).pin
  change (Sum.inl (Atlas.reflect ((ρ).val • (σ₀ • v.1) + u.center),
    ρ * (j.a * v.2.1),v.2.2) : Item) =
    .inl (s.localAt N i v.1,ρ * (j.a * v.2.1),v.2.2)
  have hu : u.center = s.offset N (s.pair N i) := by
    rw [Atlas.Resolution.offset,Atlas.Resolution.normal,Atlas.Resolution.center,s.pair_eq]
    rfl
  rw [smul_smul,hm,hu,s.local_mirror N i v.1 hi]
  rfl

end Coupling.Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
