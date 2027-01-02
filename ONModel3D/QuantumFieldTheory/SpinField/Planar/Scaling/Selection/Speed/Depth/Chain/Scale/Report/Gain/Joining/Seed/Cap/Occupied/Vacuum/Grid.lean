module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Restriction

/-! Enter the measured mixture once. Restricting it is exactly the restriction of its individual active sets, even at a partially occupied cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum

open Finset Network Network.Flow Spherical
open Spherical.Projection.Registration (Model vacuum)
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Separate Tested product_tested)
open Letter.Period.Magnetic.Initial.Place (blank)
open Letter.Period.Magnetic.Placement (Layout stack place)
open Slot (Mass Local point)
open scoped Classical

variable {κ : Type} {F G : Frame κ}
    {u b s r c : ℝ} {θ : Wide} {k : ℕ} {V : Finset Site} {M : Model F}

local notation "north₀" => Graph.single Atlas.north Atlas.north_norm
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

open Acceleration.Support (toSlot unit)
open Slot (scale)
variable (ℓ : ℕ) (hA : 1 ≤ G.protect) (hu : (scale G ℓ).val/2 < 1/2)
    (L : Layout G ((scale G ℓ).val/2) b V.card)
    (D : Mass G b →L[ℝ] N Graph)
local notation "r₀" => Subtype.val (scale G ℓ)
local notation "E₀" => Acceleration.Support.Space G (r₀/2) r₀ {0}
local notation "empty₀" => Acceleration.Support.point θ (unit G (r₀/2) r₀ {0})
local notation "Q₀" => Mirror.pack ℓ θ hA hu L

open Spherical.Atlas (Cell)
open Spherical.Pressure
open Spherical.Pressure.Geometry (active)
open Spherical.Projection.Coupling (compatible)
variable {n : ℕ} {F' : Frame κ} {v₀ R : ℝ}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (S : U →L[ℝ] Mass F' v₀) (P : Finset (Cell n) → N Graph →L[ℝ] U)
    (ha : 0 ≤ R) (m : ℕ) (p : ℝ) (k₀ : ℕ)
    (ι : Site → Cell n) (Y : ↥V → Acceleration.Support.Space G ((scale G ℓ).val/2) (scale G ℓ).val {0})

local notation "W₀" => Spherical.Projection.Carrier.Common (Mass F' v₀)
local notation "Y₀" => piece ℓ hA hu L D θ Y
local notation "f₀" => grouped ι V Y₀
local notation "fee₀" => Spherical.Projection.Price.weight m p (4*k₀)
local notation "α" => (1/(n:ℝ))

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def input (θ : Wide) : Grid.Body n ha (W₀) :=
  entry S P ha m p k₀ (grouped ι V (piece ℓ hA hu L D θ Y))

local notation "B₀" => input ℓ hA hu L D S P ha m p k₀ ι Y θ

theorem input_at {i : Finset (Cell n)} (hi : i ∈ active n R ha) :
    Grid.Record.coordinate i (B₀) = Grid.Actual.enter S P i ((fee₀) i.card • f₀ i) :=
  coordinate S P ha m p k₀ (f₀) hi

theorem input_mem {a δ : ℝ} {η : Wide} {ρ : Critical.Spacing}
    (hv : ∀ X ⊆ V, Carried (M.Valid Cell.center α (X.image ι)) (Y₀ X))
    {i : Finset (Cell n)} (hi : i ∈ active n R ha) :
    Grid.Record.coordinate i (B₀) ∈ compatible M a δ η ρ S P i :=
  grouped_legal S P ha m p k₀ ι V (Y₀) hv hi

theorem input_restricted (Z : Finset Site) :
    input ℓ hA hu L D S P ha m p k₀ ι (retain ℓ Z Y) θ =
      entry S P ha m p k₀ (grouped ι (V ∩ Z) (Y₀)) := by
  rw [input,retained_sets]

variable (hn : 0 < n)
    (hp : ∀ x : Local G b, D (Slot.point θ x) = c ^ count x.val.2 •
      M.raw (1/(n:ℝ)) (Graph.single Atlas.north Atlas.north_norm x.val))
    (ht : ∀ {f : N Graph → ℝ}, Tested f → Tested (f ∘ D))

include hp ht in
theorem input_sum {φ : Convolution.Space M r →ₗ[ℝ] ℝ} {d : ℝ}
    {x : Grid.Record n ha (W₀)} {hb : 0 < m}
    (h : Grid.Reading.Measures x hb p d k₀ φ) :
    x.layer.Z (B₀) = φ (lift M (Grid.Reading.step_pos hn) r (D (Q₀ (fun i => empty₀ + Y i)))) := by
  refine (board_sum (hn := hn) S P ha m p k₀ ι V (Y₀) h
    (piece_empty ℓ hA hu L D (Grid.Reading.step_pos hn) hp r Y)
    (fun X _ Z _ hx => piece_product ℓ hA hu L D (Grid.Reading.step_pos hn) hp ht r Y hx)).trans ?_
  rw [← map_sum,← map_sum,piece_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
