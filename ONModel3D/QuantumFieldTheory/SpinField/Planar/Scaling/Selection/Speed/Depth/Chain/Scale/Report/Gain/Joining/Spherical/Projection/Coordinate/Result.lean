module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Equivariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Flow

/-! The same printed graph supplies both stationary parity
sectors after removing the vacuum. No parity assumption on the
unprojected radial templates is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Network.Flow.Slot (Local Line point)
open Calibration.High
open scoped Ring

namespace Coordinate

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

open Equator.Rigid (normalizedKernel)
open Acceleration.Graph (program program_succ unitStep listing)
open Network.Mobius (Ball Outer)
open Network.Mobius.Table (Converges Kit zoom stretch zoom_zero symmetric)
local notation "K" => normalizedKernel Q
local notation "r₀" => Network.Mobius.Table.unit

open Acceleration
open Acceleration.Graph (Related displace)
open Network.Mobius (Inner)
open Network.Mobius.Table (Clean clean_mono clean_push clean_finite)
local notation "graphAt" => Acceleration.Graph.table K Δ X.k X.F

open Mark (Book negative)
open Letter.Packet.Field.Annulus.Symmetry (action halfTurn action_starProjection)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace

variable (s : Spectrum Q Δ) {b : Book κ} {J : Mark.Space ℝ →ₗ[ℝ] ℝ}
    (he : X.F.ends = b.ends) (h : Mark.Agrees J (normalizedKernel Q) Δ) (hs : Mark.Similar J)
    (hi : Mark.Orbit.Invariant b ℝ) (hg : Mark.Keeps J negative)

include he h hs hi hg

theorem sectors (hp₀ : 0 ≤ p) (hp : p ≤ 3) (hd : 3 < d)
    {ε : ℝ} (hε : ε^2 = 1) :
    let f := graph X s (physical_even X he h hs hi hg)
    let g := radial s hp₀
    ∃ c > (0:ℝ), ∃ M ≥ (1:ℝ), ∀ᶠ n : ℕ in atTop, ∀ᶠ v in 𝓝 X.base,
      ∃ R : g.space ε ≃L[ℝ] g.space ε,
        Nonempty (Band.Sector X (f.projection ε hε) (g.projection ε hε) n v R c M) := by
  obtain ⟨hb,he'⟩ := Signed.Data.projection_norm (normal s hp₀) hε
  exact Band.sector X ((graph X s (physical_even X he h hs hi hg)).projection ε hε)
    ((radial s hp₀).projection ε hε) hp hd (fit X s he h hs hi hg hp₀ hε) hb he' (preserved s hp₀ X hε)

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
