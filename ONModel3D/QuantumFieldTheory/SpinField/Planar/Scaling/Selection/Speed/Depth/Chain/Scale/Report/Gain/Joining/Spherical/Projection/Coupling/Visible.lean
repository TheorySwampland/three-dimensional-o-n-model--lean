module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Spin

/-! A single neighborhood of the moving table works for every
microscopic chart and every face of every initial mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell)
open Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic
open Footprint (realize SeedPair)
open Network.Flow.Slot (Mass Local)
open Mark (negative)
open Mark.Orbit (polarity push)
open scoped Classical Topology
open Filter

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {δ K u s C ε : ℝ} {ρ : Spacing} {n : ℕ} {v : Atlas.Space}

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Network.Eliminate (low)
open Calibration.High (Supply)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {k : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X k} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c s) (g : Arm.Geometry M K) (he : K = 4*M.radius)
    (l : Patch.Mesh M K n) (i : Cell n)

local notation "W" => Carrier.Common (Mass X.F u)
local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "i₀" => Orientation.choose i

structure Visible (δ : ℝ) : Prop where
  exact_letter : ∀ (n : ℕ) (l : Patch.Mesh M K n) (i : Cell n) x, j.Correct g he l i δ x
  cost : ∀ (n : ℕ) (l : Patch.Mesh M K n) (i : Cell n),
    ‖j.picture g he l i δ‖ ≤ ‖j.sample Δ‖ + 1
  sign : ∀ (n : ℕ) (l : Patch.Mesh M K n) (i : Cell n) x,
    Polarity.neg (j.picture g he l i δ x) = j.picture g he l i δ (Coordinate.spin sp p x)
  internal : ∀ (n : ℕ) (l : Patch.Mesh M K n) (i : Cell n) x,
    spin (initial j g he l i δ x) = initial j g he l i δ (Coordinate.spin sp p x)

theorem visible (hs : ∀ y : E, X.m.Q (push negative y) = Coordinate.spin sp p (X.m.Q y)) :
    ∀ᶠ v in 𝓝 X.base, Visible j g he (Slot.dimension X.o η v) := by
  have ht := X.gauge.dimension_analytic.continuousAt.tendsto
  rw [X.gauge.height] at ht
  apply ht.eventually
  filter_upwards [j.uniform,picture_sign (K := K) j hs,initial_spin j g he hs] with δ h₁ h₂ h₃
  exact ⟨fun n l i => (h₁ K g he n l i).2,fun n l i => (h₁ K g he n l i).1,h₂ g he,h₃⟩

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
