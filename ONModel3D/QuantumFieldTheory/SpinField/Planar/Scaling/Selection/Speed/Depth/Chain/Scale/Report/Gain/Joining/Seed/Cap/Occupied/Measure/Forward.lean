module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Propagate

/-! The centered value is an admissible input to every single-site probe in the active region. -/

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


def Forward (t : Grade.Raw l book η C₀ A₀ Δ)
    (d : Grid.Orbit.Step M E U n b ha k c D B p δ R Z H L C)
    (u : Grid.Orbit.Fiber M E (n*b)) : Prop :=
  ∀ i : Cell (n*b), ∀ x ∈ u.space {i},
    Matches M t i (total x) (total (d.w.point i x))

theorem Forward.centered (h : Forward t d u) (hy : Grid.Orbit.Propagate d u y)
    {v : Grid.Body (n*b) ha (W₀)} (hv : v ∈ u.states ha) (i : Cell (n*b)) :
    Matches M t i (total ((Y₀).image v (.inl {i})))
      (total (d.w.point i ((Y₀).image v (.inl {i})))) :=
  h i _ (hy.input hv i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure
end
