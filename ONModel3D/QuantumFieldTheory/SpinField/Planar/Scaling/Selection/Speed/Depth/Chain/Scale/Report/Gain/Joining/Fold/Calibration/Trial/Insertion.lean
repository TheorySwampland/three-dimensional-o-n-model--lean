module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Tariff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Drive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Live.Balance

/-! Keep both charged insertion widths on the physical lift, with the same real trajectory and uniform radius. -/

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
local notation "trial" => MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A
local notation "base₀" => BaseTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ A

variable {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {q : Quote (Spectrum.measured hν hS hp hw hQ)}

abbrev strongTuning (a : Paired x q M) : Flow.Tuning (Fin a.B.n) :=
  {a.B.t.tuning with normal := a.B.t.result.normal, vacuum := a.B.t.result.vacuum}

scoped instance strongIndex (a : Paired x q M) : Nonempty (Fin a.B.n) := a.B.t.nonempty

variable {a : Paired x q M}

local notation "m₀" => tri (L.a*k)
local notation "Λ" => (A × Tag.Bits)
local notation "X₀" => a.R.supply
local notation "F₀" => a.R.supply.atWidth a.R.θ a.R.small
local notation "op₀" => Calibration.High.Supply.replacement (F₀) a.R.gap sp₀ a.R.k
local notation "π₀" => Letter.Period.Magnetic.Initial.Orbit.project (bits x.ρ)
local notation "r₂" => Subtype.val (scale a.B.X.F a.R.ℓ)
local notation "Y₀" => π₀ (a.R.Y Δ₀)
local notation "Z₀" => Letter.Period.Magnetic.Recovery.Local.Start.initial (Calibration.High.Supply.h F₀) a.B.X.c a.R.a₀ Δ₀
local notation "A₀" => (‖a.R.supply.m.lift a.Z.n‖ + 1)
local notation "R₀" => (((Stress.Fixed.Construction.Mesh.Root.Block.width m₀:ℝ)^M)⁻¹)
local notation "size₀" => ((Fintype.card Λ:ℝ) * (a.Z.T+1))
local notation "J₀" => a.B.J.atWidth a.B.t.result.solution.steady a.R.μ (a.R.less.le.trans a.R.small)

local notation "law₀" => Carrier.Spin.uniform Λ

open Network.Flow (Family)
open Shield.Spectator.Family (along_zero along_analytic)
open Precision.Seed.Bare.Rooted (paired_widths)
open Start.Realization.Probe (vector velocity)
open Start.Transfer.RealArc (Rates)
open Shield.Frontier.Letter.Activation.Route.Trace.Component.Address (balancedRoot)
open Experiment (Direction)
open QFTInfra.Foundation

variable {c : Column a} {pad : A × Tag.Bits} {k₁ q₁ q₂ : ℝ}
    (u : Tariff c pad k₁ q₁ q₂)
    {s : x.Session} {t : s.Record} {z : t.Sheet} (v : Motion a z)
    {ι' : Type} [Fintype ι'] (π : (ι' → ℝ) → Modes x.v)

local notation "dc" => x.s.setup.orthonormalBasis.toBasis.equivFunL.toContinuousLinearMap
local notation "Γ" => dc ∘ π
local notation "φ₀" => fun b : Modes x.v => fun j => t.b j (dc b)
local notation "V₁" => Direction φ₀ π
local notation "γ₀" => fun i : V₁ => fun τ : ℝ => Γ (τ • i.val)
local notation "y₀" => v.f ∘ Γ
local notation "v₀" => fun i : V₁ => fun τ : ℝ => Acceleration.Start.Realization.Probe.vector v.B Γ (τ • i.val) i.val
local notation "N₀" => a.strongTuning
local notation "u₀" => r₂*(1/2+a.R.δ)
local notation "u₁" => r₂*(1/2+Live.aperture m₀ (max a.B.u x.v.a) a.R.δ)
local notation "v₂" => r₂*Precision.Chart.Child.inside m₀ (max a.B.u x.v.a)
local notation "curve" => a.B.J.move ∘ y₀
local notation "E₁" => fun (h₀ : y₀ 0 = a.B.t.frame.slice a.B.t.gain.sheet a.R.μ.width)
    (ha : AnalyticAt ℝ y₀ 0) (i : V₁) =>
  And.left (paired_widths a.B.t J₀ a.R.less a.R.small (along_zero h₀ i.val) (along_analytic ha i.val))

set_option maxHeartbeats 1150000 in
abbrev Insertion :=
  InsertionFamily (V₁) a.B.X.F N₀ u₁ u₀ r₂ v₂ a.B.u
    (y₀ 0 = a.B.t.frame.slice a.B.t.gain.sheet a.R.μ.width) (AnalyticAt ℝ y₀ 0)
    (∀ i : V₁, (γ₀ i) 0 = 0 ∧ AnalyticAt ℝ (γ₀ i) 0 ∧
      (∀ᶠ τ : ℝ in 𝓝 0, (fun j => t.b j (γ₀ i τ)) = 0) ∧
      Orbit.OnArc.{0} a.B.t J₀ z.V t.b a.R.μ (a.R.less.le.trans a.R.small) v.f (γ₀ i) ∧
      v₀ i =ᶠ[𝓝 0] Acceleration.Start.Realization.Probe.velocity v.B (γ₀ i))
    (fun base analytic _ positive width C M i =>
      Start.Seam.Full (E₁ base analytic i) a.B.t.result.solution positive
        a.B.t.gain.one (v₀ i) width r₂ C M 0)
    (fun _ _ _ _ _ room setup bulk _ _ seam =>
      Live.Uniform (M := M) (P₁ := a.Z.P) (D := a.Z.D) (hw := a.R.less)
        (hgap := a.R.gap) (k₀ := a.R.k) (ρ := bits x.ρ) (G := c.S.grading)
        (U := c.U) (p₀ := law₀) (fee := c.fee) (K₃ := size₀)
        c.z a.Z.g u.paid a.R.length c.buffer x.v.interior pad (fun i : V₁ => i.val) curve
        (fun i => balancedRoot (G := a.B.X.F) (T := N₀) (seam i) room setup bulk
          a.R.less (r₂*a.B.u) a.R.H))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
