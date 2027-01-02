module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Live.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Separation
import Mathlib.Tactic.NormNum

/-! The private aperture fits the initial physical column. Each protected leg remains shorter than one quarter of the grid spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired

open Critical Filter MeasureTheory NonGaussian Stress Reference
open Meet.Restart.Tagged (reader)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Packet.Field (rebase Model)
open Chain.Scale.Report.Gain.Ladder (tri width_tri)
open Chain.Scale.Cap.Physical (Stationary Layout CutWidths)
open Equator.Law (dimension)
open Network.Eliminate (low)
open Network.Flow (Spectrum Wide)
open Selection.Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Chain.Scale.Report.Gain.Joining
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted (Anchored FieldFamily)
open Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
  (Quote Display Register Block outerProtection)
open scoped Classical Topology

set_option maxHeartbeats 3800000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 250000
open Network
open Network.Flow.Slot (scale)
open Calibration.Parent.Seed
open Acceleration

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}
    {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hQ : Q ∈ clusterLaws ν S p} {hw : Equator.Rigid.Measured ν S p}
    [FiniteDimensional ℝ (low Q (dimension p Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension p Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀}
    {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k M k₀ : ℕ} {σ C₀ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}
    [FiniteDimensional ℝ (low Q (dimension p Q) 3)]

local notation "Δ₀" => dimension p Q
local notation "sp₀" => Spectrum.measured hν hS hp hw hQ
variable {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {q : Quote (Spectrum.measured hν hS hp hw hQ)}

variable {a : Paired x q M}

local notation "m₀" => tri (L.a*k)
local notation "r₂" => Subtype.val (scale a.B.X.F a.R.ℓ)
local notation "u₁" => r₂*(1/2+Live.aperture m₀ (max a.B.u x.v.a) a.R.δ)

theorem private_scale : r₂ ≤ 1/3 := by
  have hh := a.R.length
  calc
    _ ≤ a.B.X.F.ratio.val^hh.index * r₂ :=
        le_mul_of_one_le_left hh.positive.le
          (one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 3).trans hh.ratio))
    _ = a.B.X.F.ratio.val⁻¹ := hh.zoom_mul
    _ ≤ 1/3 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hh.ratio

theorem private_narrow : u₁ ≤ r₂ := by
  obtain ⟨_,_,_,_,hu,_,hv⟩ := Live.radii m₀ a.R.length x.v.actual.narrow
  have h := mul_nonneg a.R.length.positive.le
    ((by norm_num : (0:ℝ) ≤ 1/3).trans a.R.length.lower)
  exact hu.trans ((le_add_of_nonneg_right h).trans hv)

theorem private_fits : u₁ ≤ a.B.u :=
  (private_narrow (a := a)).trans ((private_scale (a := a)).trans a.R.length.lower)

theorem private_short {X : Finset Site} (z : Support.Fiber a.B.X.F u₁ r₂ X) :
    Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice.Short a.B.X.F r₂ z.val :=
  Shield.Frontier.Letter.Activation.Route.Trace.Chart.separated_at a.pair
    L.protect a.separated a.R.ℓ (private_narrow (a := a)) z.property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
