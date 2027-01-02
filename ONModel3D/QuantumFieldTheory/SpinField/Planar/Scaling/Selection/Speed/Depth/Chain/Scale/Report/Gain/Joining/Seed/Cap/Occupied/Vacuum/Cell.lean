module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Remainder

/-! The untouched factor is a genuine restriction of the measured state. It retains precisely the connected coordinates disjoint from the touched cells. -/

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
    {o : F.Tables} {l : Grade.Gain F o} (h : Plane.Priced l θ G b M)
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
local notation "fee₀" => Spherical.Projection.Price.weight m p (4*k₀)
local notation "α" => (1/(n:ℝ))

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


open Real (exp)
variable {η : Wide} {ξ d q : ℝ} {K : ℕ}
    (hn : 0 < n) (h₁ : (1/(n:ℝ)) ≤ 1/8) (hd : ∀ i, 16*(1/(n:ℝ)) ≤ (L.scale i).val)
    (hι : ∀ j, (V.filter (fun i => ι i = j)).card ≤ K)
local notation "D₀" => h.send α
local notation "F₁" => piece ℓ hA hu L D₀ θ Y

theorem partial_sum (U : Finset Site) (hU : U ⊆ V) :
    (∑ A ∈ U.powerset, F₁ A) = D₀ (Q₀ (fun i => empty₀ + retain ℓ U Y i)) := by
  rw [← piece_sum]
  have he : U.powerset = V.powerset.filter (fun A => A ⊆ U) := by
    refine Finset.ext fun A => ?_
    rw [mem_filter,mem_powerset,mem_powerset]
    exact ⟨fun h => ⟨h.trans hU,h⟩,And.right⟩
  rw [he,sum_filter]
  exact sum_congr rfl fun _ hA₁ =>
    (retained_piece ℓ hA hu L D₀ Y U (mem_powerset.mp hA₁)).symm

theorem outside_group (X : Finset Site) (i : Finset (Cell n)) :
    grouped ι V (piece ℓ hA hu L D₀ θ (retain ℓ (outside ι V X) Y)) i =
      if Disjoint i (X.image ι) then grouped ι V (F₁) i else 0 := by
  split
  next he =>
    exact unchanged ℓ hA hu L D₀ Y (outside ι V X) ι fun _ hi hj =>
      mem_filter.mpr ⟨hi,disjoint_left.mp he hj⟩
  next he =>
    refine absent ℓ hA hu L D₀ Y (outside ι V X) ι fun hs => he ?_
    refine disjoint_left.mpr fun j hj ha => ?_
    obtain ⟨a,ha',rfl⟩ := mem_image.mp (hs hj)
    exact (mem_filter.mp (mem_inter.mp ha').2).2 ha

local notation "B₁" => input ℓ hA hu L D₀ S P ha m p k₀ ι

theorem outside_at (X : Finset Site) {i : Finset (Cell n)} (hi : i ∈ active n R ha) :
    Grid.Record.coordinate i (B₁ (retain ℓ (outside ι V X) Y) θ) =
      if Disjoint i (X.image ι) then Grid.Record.coordinate i (B₁ Y θ) else 0 := by
  rw [input_at ℓ hA hu L D₀ S P ha m p k₀ ι _ hi,
    input_at ℓ hA hu L D₀ S P ha m p k₀ ι Y hi,outside_group]
  split
  · rfl
  rw [smul_zero,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
