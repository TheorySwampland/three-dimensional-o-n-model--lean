module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Activity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Orbit

/-! Sum the original graded words of the selected physical column before switching on the tilt. Each unused cell then contributes exactly the unit graph. -/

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
open Calibration.Parent.Seed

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
local notation "trial" => MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A
local notation "base₀" => BaseTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ A

variable {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {q : Quote (Spectrum.measured hν hS hp hw hQ)}


variable {a : Paired x q M} (c : Column a)
open Acceleration.Support (point unit Space)
open Network.Flow.Slot (scale)
open Precision.Chart.Child (word word_total)
open Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum (change expand)
local notation "m₀" => tri (L.a*k)
local notation "Λ" => (A × Tag.Bits)
local notation "F₀" => a.R.supply.atWidth a.R.θ a.R.small
local notation "r₀" => Subtype.val (scale a.B.X.F a.R.ℓ)
local notation "Y₀" => c.U (Calibration.High.Supply.base F₀)
local notation "q₁" => word a.R.ℓ c.S.grading a.B.X.h.upper a.B.X.h.fit.one a.R.θ Y₀
local notation "empty₀" => point a.R.θ (unit a.B.X.F (r₀/2) r₀ {0})

theorem Column.total_words : ∑ w, (q₁) w = empty₀ := by
  have hv := (Precision.Chart.Child.orbit c.branch).1
  rw [c.width_eq,c.op_eq] at hv
  exact word_total a.R.ℓ c.S.grading a.B.X.h.upper a.B.X.h.fit.one a.R.θ Y₀ hv

theorem Column.partition {R : ℕ} {T : Translation.Tilt (Word Λ m₀)} {τ : ℝ}
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥(box R) =>
      Space a.B.X.F (r₀/2) r₀ {0}) ℝ)
    (hp : Translation.Positive T τ)
    (hq : ∀ y : ↥(box R) → Word Λ m₀, O (fun i => q₁ (y i)) =
      Precision.Chart.exposed T τ (box R) y) :
    (∑ X ∈ (box R).powerset, O (fun i =>
      if i.val ∈ X then change (q₁) T τ i.val else empty₀)) = (T.partition τ).re :=
  expand (q₁) O hp hq c.total_words

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
