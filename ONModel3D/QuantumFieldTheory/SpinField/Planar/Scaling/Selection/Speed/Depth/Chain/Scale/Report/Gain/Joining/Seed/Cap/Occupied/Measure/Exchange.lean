module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Exchange

/-! Exchange the measured cluster against a joint reader only at a live single cell. Both its location and the complete exterior support are restricted to the live region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical
open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Spherical.Projection.Carrier.Common E)) (y : Record n ha (Spherical.Projection.Carrier.Common E))
    (w : Stage M E U n b ha c D B)
    (a : Bool → Anchor (n*b))

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 140000

open Pressure.Convolution (Carried lift)
open Spherical.Projection.Registration (vacuum)
open Seed.Cap.Occupied

attribute [local irreducible] Geometry.source Cost.Stage.dispatch

variable (r : ℝ)

local notation "σ" => 1/((n*b:ℕ):ℝ)
local notation "ρ" => 1/(n:ℝ)
local notation "τ" => (ρ)/2

variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Spherical.Projection.Carrier.Common E) (Spherical.Projection.Carrier.Common E) k b p c D H)
    (he : x.Even m)

local notation "ℓ" => letter M r E x.width w.positive p D k
local notation "ℓ₀" => letter M r E y.width w.positive p D k
local notation "Y" => (x.axis m he)
local notation "Ω" => Spherical.Projection.Carrier.Common E
local notation "λ₀" => (step_pos w.width)
variable (v : Body (n*b) ha (Spherical.Projection.Carrier.Common E))
open Letter.Period.Magnetic.Initial (Tested)
local notation "W₀" => Convolution.Space M r
local notation "G₀" => blocks (graph (close n b A ha))
local notation "S₀" => source n b A ha
local notation "Y₀" => Cost.Axis.image (x.axis m he) v

variable (h₀ : total m.empty = M.raw (1/((n*b:ℕ):ℝ)) vacuum) (ht : ∀ i, m.take i = 1)
    (hz : ∀ i ∈ active (n*b) A ha,
      Carried (M.Valid Cell.center (1/((n*b:ℕ):ℝ)) i) (total (Record.coordinate i v)))
    (hp : ∀ i : Cell (n*b), Carried (near M n {i})
      (total (w.point i ((x.axis m he).image v (.inl {i})))))

include h₀ ht hz hp in
theorem exchange_inside {S : Finset (Cluster (n*b))} (hS : S ⊆ (S₀))
    (hA : 3*M.radius ≤ A) (φ : (W₀) →ₗ[ℝ] ℝ)
    (hφ : Tested fun x => φ (Convolution.project M r x))
    (h : ∀ i : Cell (n*b), {.inl {i}} ∈ S → ∀ t : Finset (Cell (n*b)),
      t ⊆ S.biUnion unionChild → ∀ O, near M n t O →
      (∀ y ∈ t, 2*(M.radius*(τ)) < dist i.center y.center) →
      φ (lift M (step_pos x.width) r (total ((Y₀) (.inl {i}))) *
        Convolution.project M r (M.raw r O)) =
      φ (lift M λ₀ r (total (w.point i ((x.axis m he).image v (.inl {i})))) *
        Convolution.project M r (M.raw r O))) :
    Interpret.Exchanges (G₀) S
      (Interpret.component x.layer.G x.layer.S (((Y).local_fee.field (q.parameters x)).a v)
        (Interpret.first x.board (ℓ) v))
      ((Draw.registration x y w a).original (Interpret.placed x y a q m he v (ℓ))) φ := by
  have hs : ∀ j ∈ atoms x.layer.G x.layer.S, Carried (M.Valid Cell.center (σ)
      (Cost.visible j)) (total ((Y₀) j)) := fun _ hj => atom_support x m he h₀ ht v hz hj
  refine inside _ _ hA φ hφ ?_ ?_ ?_
  · intro j hj
    erw [before_at x r q m he v h₀ ht]
    exact before_near x w r (Y₀) hs (hS hj)
  · intro j hj
    rw [average_at x y a r q m he v (hS hj)]
    exact average_near x w a r (Y₀) hs hp (hS hj)
  intro j hj t ht' O hO he'
  erw [before_at x r q m he v h₀ ht,average_at x y a r q m he v (hS hj)]
  by_cases hv : ∃ i : Cell (n*b), j = {.inl {i}}
  · obtain ⟨i,rfl⟩ := hv
    erw [before_one x,average_point x]
    erw [child_singleton] at he'
    exact h i hj t ht' O hO (he' i (mem_singleton_self _))
  rw [average_other w a r (Y₀) hs (hS hj) (not_exists.mp hv)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading
end
