module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Menu.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Menu.Stamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Chosen
import Mathlib.Tactic.Linarith

/-! Each correction of the actual menu column extends along the insertion
ray and vanishes against all exterior families on a common neighborhood. -/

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

set_option maxHeartbeats 2200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 250000
open Network
open Precision.Seed.Bare.Rooted (FieldPrint FieldChart)
open Calibration.Parent.Seed
open Chain.Scale.Cap.Physical (Modes)
open Network.Flow.Slot (Mass scale)
open Letter.Period.Magnetic.Report (Step)
open Meet.Terminal (rule)
open Precision.Seed.Bare.Rooted (Prepared Priced)
open UniqueCFT.Report (Law)
open Acceleration
open Chain.Scale.Report.Gain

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
local notation "Λ" => (A × Tag.Bits)
local notation "X₀" => a.R.supply
local notation "F₀" => a.R.supply.atWidth a.R.θ a.R.small

open Experiment (Direction)
variable {c : Column a} {pad : A × Tag.Bits} {k₁ q₁ q₂ : ℝ}
    {u : Tariff c pad k₁ q₁ q₂}
    {s : x.Session} {t : s.Record} {z : t.Sheet} {v : Motion a z}
    {ι' : Type} [Fintype ι'] {π : (ι' → ℝ) → Modes x.v} (d : Insertion u v π)

local notation "dc" => x.s.setup.orthonormalBasis.toBasis.equivFunL.toContinuousLinearMap
local notation "Γ" => dc ∘ π
local notation "φ₀" => fun b : Modes x.v => fun j => t.b j (dc b)
local notation "V₁" => Direction φ₀ π
local notation "curve" => a.B.J.move ∘ v.f ∘ Γ
local notation "r₂" => Subtype.val (scale a.B.X.F a.R.ℓ)
local notation "ray" => fun i : V₁ => fun τ : ℝ => curve (τ • i.val)
local notation "word₀" => Precision.Chart.Child.word a.R.ℓ c.S.grading
  a.B.X.h.upper a.B.X.h.fit.one a.R.θ (c.U (Calibration.High.Supply.base F₀))

open Shield.Spectator.Family (along_zero along_analytic)
open Letter.Period.Magnetic.Recovery (Exterior)
open Support (Space toSlot)

include d in
set_option maxHeartbeats 3400000 in
theorem Insertion.menu_null [Nonempty κ]
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    (r : z.Report) (hπ : AnalyticAt ℝ π 0) (hz : π 0 = 0) (i : V₁)
    (e : low Q Δ₀ a.B.cutoff) :
    ∃ f : ℝ → Space a.B.X.F (r₂/2) r₂ {0}, AnalyticAt ℝ f 0 ∧
      f 0 = (show Space a.B.X.F (r₂/2) r₂ {0} from c.z.source e) -
        ∑ w, c.z.Y.probe w e • word₀ w ∧
      ∀ᶠ τ in 𝓝 (0:ℝ), ∀ W, Exterior a.B.X.F (r₂/2) W →
        Flow.Slot.pairing a.B.X.h.fit.one a.half_spacing a.R.θ W a.B.X.o
          (a.B.X.F.widen a.R.μ.val a.R.θ.val (ray i τ)) (toSlot r₂ (f τ)) = 0 := by
  have hσ : Δ₀+2*σ ≤ 3 := by linarith only [x.gap,x.positive]
  exact c.toSignal.null_curve hσ a.half_spacing (a.clearance c)
    (γ := ray i) (along_zero d.initial i.val) (along_analytic d.regular i.val)
    (d.menu_stamps hs r hπ hz i) e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
