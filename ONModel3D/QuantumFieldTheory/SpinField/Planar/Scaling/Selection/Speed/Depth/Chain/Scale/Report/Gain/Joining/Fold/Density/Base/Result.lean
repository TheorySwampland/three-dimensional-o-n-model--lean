module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Base.Uniform

/-! The base layer derivative has the asserted spatial sum for every real test with the chosen moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density

open Critical Reference NonGaussian Filter Asymptotics
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Actual Network Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Weight (actual)
open scoped Classical Topology Chain.Scale.Nearby

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)] [BorelSpace (A × Tag.Bits)]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {v : Model Q Δ m (A × Tag.Bits)} {ν : Collision.State}
    {β : ℝ} {hβ : 0 < β}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ} {z : Stationary v}
    {g l : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters (A × Tag.Bits)}
    {r : Route (A × Tag.Bits) (Recovery.Letter.Word (A × Tag.Bits) m)}
    {f : ℕ → Update.Layers (A × Tag.Bits)}
    {C : Bridge.Calibration hν ε δ M z g w Z hβ r f}
    [FiniteDimensional ℝ (Modes v)] {j : ℕ → ℕ}
    (d : Potential.Directions (Potential.Exact.profile C) z.setup.orthonormalBasis)

open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Actual.Ancestor.Horizon (Wide)
open Meet.Taylor (table)
open Meet.Reading (project)
open Real (exp)
open PowerSeries (coeff)
open Density.Transfer (insertion atLayer extent)
open Potential.Cell (value)
open Potential.Center (corrected)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

local notation "B" => z.setup.orthonormalBasis
local notation "A₀" => A × Tag.Bits
local notation "e₀" => fun s => Depth.move (-(j s:ℤ)) s
local notation "p₀" => Potential.Exact.profile C

variable [l.NeBot]

theorem at_base (hb : Actual.Bridge.Calibration.Bound hν ε δ M)
    (hw : Wide g l w J (Lag.cellScale j) C.R C.S)
    (ht : ∀ᶠ s in l, j s ≤ actual w J s) :
    Transfer.AtBase d l J j := by
  intro k b
  obtain ⟨r,hr,h⟩ := Base.uniform d hb hw ht k b
  refine ⟨r,hr,fun L => ?_⟩
  obtain ⟨t,h₀⟩ := h L
  obtain ⟨H,hH⟩ := Base.fit (Scope.position hw) b m t
  refine ⟨H,?_⟩
  filter_upwards [h₀,hH] with s hs hu
  refine ⟨Base.cutoff j b m t s,hu.1,hu.2.1,?_⟩
  intro E hE x hx i f₀ D hD hF
  exact Base.restore _ hD (hs hE x hx i _ (Base.normalize _ hD hF))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density
end
