module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Test

/-! Apply the single-cell equality to a fixed pair of admissible exterior graphs. Both original and replaced singletons remain in the same exterior chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch (Separated)
open Spherical.Pressure
open Spherical.Pressure.Convolution (project lift)
open Spherical.Atlas (Cell)
open QFTInfra.Foundation (Point)
open Lens (View)
open Observe (Admitted Fixed vertex)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s q U B ζ : ℝ} {hζ : 0 < ζ}
    {c : Point 2} {r : ℝ} {v : View F c r} {J g u : Graph}
    {b n : ℕ} {i : Cell (n*b)} {y z : N Graph}

structure Free (v : View F c r) (M : Model F) (U : ℝ) (side : Bool)
    (J : Graph) (n : ℕ) (i : Cell (n*b)) : Prop where
  room : M.radius*((1/(n:ℝ))/2) ≤ dist i.center (-v.axis)
  fits : ∀ f, Grid.Reading.near M n {i} f → Admitted v M U side J f

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Book κ} {η : Wide}
    {C A Δ : ℝ} {p : Grade.Raw l book η C A Δ} (d : Fixed p v M J s q U B ζ hζ)

local notation "P₀" => d.table.pair
local notation "Y₀" => vertex M s g
local notation "Y₁" => vertex M s u

set_option maxHeartbeats 1000000 in
theorem left (hf : Fit F) (hu : 0 < U) (h : Matches M p i y z)
    (hn : 0 < n) (hb : 4 ≤ b) (h₀ : 0 < 1/((n*b:ℕ):ℝ)) (h₁ : 0 < 1/(n:ℝ))
    (hi : Free v M U true J n i)
    (hg : Admitted v M U true J g) (ht : Admitted v M U false J u)
    (ha : ∀ f, Grid.Reading.near M n {i} f → Separated M f g) :
    (P₀) (lift M h₀ s y * (Y₀)) (Y₁) = (P₀) (lift M h₁ s z * (Y₀)) (Y₁) := by
  obtain ⟨Z,hZ,he⟩ := d.first hf hu hg ht
  let L := (P₀).flip (Y₁)
  let φ := L.comp (LinearMap.mul ℝ _ (Y₀))
  have hφ : Tested fun x => φ (project M s x) := Folded.factor (φ := L) (d.table.first (Y₁)) (Y₀)
  rw [mul_comm _ (Y₀),mul_comm _ (Y₀)]
  refine h.test hn hb h₀ h₁ v.norm_axis hi.room hφ hZ ?_
  intro f hh
  change (P₀) ((Y₀) * vertex M s f) (Y₁) = _
  rw [mul_comm _ (vertex M s f)]
  exact he f (hi.fits f hh) (ha f hh)

set_option maxHeartbeats 1000000 in
theorem right (hf : Fit F) (hu : 0 < U) (h : Matches M p i y z)
    (hn : 0 < n) (hb : 4 ≤ b) (h₀ : 0 < 1/((n*b:ℕ):ℝ)) (h₁ : 0 < 1/(n:ℝ))
    (hi : Free v M U false J n i)
    (hg : Admitted v M U true J g) (ht : Admitted v M U false J u)
    (ha : ∀ f, Grid.Reading.near M n {i} f → Separated M f u) :
    (P₀) (Y₀) (lift M h₀ s y * (Y₁)) = (P₀) (Y₀) (lift M h₁ s z * (Y₁)) := by
  obtain ⟨Z,hZ,he⟩ := d.second hf hu hg ht
  let L := (P₀) (Y₀)
  let φ := L.comp (LinearMap.mul ℝ _ (Y₁))
  have hφ : Tested fun x => φ (project M s x) := Folded.factor (φ := L) (d.table.second (Y₀)) (Y₁)
  rw [mul_comm _ (Y₁),mul_comm _ (Y₁)]
  refine h.test hn hb h₀ h₁ v.norm_axis hi.room hφ hZ ?_
  intro f hh
  change (P₀) (Y₀) ((Y₁) * vertex M s f) = _
  rw [mul_comm _ (vertex M s f)]
  exact he f (hi.fits f hh) (ha f hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure
end
