module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Experiment

/-! Keep the same stopping panels and regular scalar tables throughout all later choices of capacity and depth. -/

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
    {u : Tariff c pad k₁ q₁ q₂}
    {s : x.Session} {t : s.Record} {z : t.Sheet} {v : Motion a z}
    {ι' : Type} [Fintype ι'] {π : (ι' → ℝ) → Modes x.v} (d : Insertion u v π)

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

local notation "ray" => fun i : V₁ => fun τ : ℝ => curve (τ • i.val)
local notation "letters" => fun i : V₁ => fun τ : ℝ =>
  c.U (a.B.X.F.widen a.R.μ.val a.R.θ.val (ray i τ))
local notation "root" => fun i : V₁ =>
  balancedRoot (G := a.B.X.F) (T := N₀) (d.seam i) d.room d.setup d.bulk a.R.less (r₂*a.B.u) a.R.H

open Letter.Period.Magnetic.Recovery (reprice)
local notation "column₀" => fun i : V₁ => fun τ : ℝ =>
  reprice (F := a.B.X.F) (le_refl a.B.u) a.R.less.le ∘ letters i τ
local notation "table₀" => fun i : V₁ => fun τ : ℝ => a.B.X.F.put a.B.X.o a.R.μ.width (ray i τ)

open Precision.Seed.Bare.Rooted (letterColumn)
open Precision.Seed (rowPrice)
open Translation.Reversal.Direct
open Turn.Draw.Local (Panel TaggedAt StoppedAt)
open Experiment.Reading (groupedReader)
open Equator.Rigid (normalizedLaw)

local notation "in₀" => c.U (Calibration.High.Supply.base F₀)
local notation "init₀" => fun i => Precision.Seed.Shrink.push a.R.ℓ a.Z.g.small
  a.Z.g.protect a.R.θ (in₀ i)
local notation "mov₀" => fun i : V₁ => fun τ j =>
  Precision.Seed.Shrink.push a.R.ℓ a.Z.g.small a.Z.g.protect a.R.θ (letters i τ j)
local notation "graded₀" => Precision.Chart.Child.word a.R.ℓ c.S.grading
  a.B.X.h.upper a.B.X.h.fit.one a.R.θ in₀
local notation "col₀" => letterColumn X₀ c.z (Meet.Terminal.rule x.v.interior 0) law₀ graded₀
local notation "row₀" => rowPrice c.z.source col₀
local notation "op" => fun K₂ : ℝ => fun i : V₁ => Euclidean.constant
  (Precision.Seed.Bare.Rooted.system (root i) a.Z.C
    (Precision.Seed.allowance a.R.θ (row₀ K₂+K₂)) a.Z.g.geometry.positive.le)

structure LaboratoryFamily (I : Type) (P : ℝ → I → Type) (View₀ : I → Type)
    (same : ∀ K : ℝ, (∀ i, P K i) → ℝ → ℝ → ℝ → (∀ i, View₀ i) → Prop)
    (reading : ∀ K : ℝ, (∀ i, P K i) → Prop) where
  K₂ : ℝ
  positive : 0 < K₂
  Y : ∀ i, P K₂ i
  cost : ℝ
  disk : ℝ
  radius : ℝ
  priced : 0 < cost
  open_disk : 0 < disk
  open_radius : 0 < radius
  Z : ∀ i, View₀ i
  equal : same K₂ Y cost disk radius Z
  live : reading K₂ Y

theorem LaboratoryFamily.of_experiments (I : Type) (P : ℝ → I → Type) (View₀ : I → Type)
    (same : ∀ K : ℝ, (∀ i, P K i) → ℝ → ℝ → ℝ → (∀ i, View₀ i) → Prop)
    (reading : ∀ K : ℝ, (∀ i, P K i) → Prop)
    (h : ∃ K₂ > (0:ℝ), ∃ Y : ∀ i, P K₂ i, ∃ cost disk ω : ℝ,
      0 < cost ∧ 0 < disk ∧ 0 < ω ∧ ∃ Z : ∀ i, View₀ i, same K₂ Y cost disk ω Z ∧ reading K₂ Y) :
    Nonempty (LaboratoryFamily I P View₀ same reading) := by
  obtain ⟨K₂,hK₂,Y,cost,disk,ω,hc,hd,hω,Z,he,hl⟩ := h
  exact ⟨⟨K₂,hK₂,Y,cost,disk,ω,hc,hd,hω,Z,he,hl⟩⟩

set_option maxHeartbeats 3000000 in
abbrev Laboratory :=
  LaboratoryFamily (V₁)
    (fun K₂ i => Panel X₀ c.z a.Z.g (op K₂ i) u.paid (ray i) M a.Z.P a.Z.D)
    (fun i => Stack.Window (Start.Transfer.RealArc.sample a.B.X.F a.B.X.o a.R.μ (ray i)))
    (fun _ Y cost disk radius Z => ∀ i,
      (Y i).costBound = cost ∧ (Y i).disk = disk ∧ (Z i).radius = radius)
    (fun K₂ Y => ∀ (α : ℝ) {ε G : ℝ} (cap : Experiment.Capacity x.v.interior c.fee ε G),
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ i : V₁, (Y i).Controlled τ ∧
      TaggedAt X₀ c.z a.Z.g u.paid (root i) (ray i) col₀ init₀ (mov₀ i)
        (row₀ K₂) K₂ α (Y i) () τ ∧
      (∀ N R, StoppedAt X₀ c.z a.Z.g u.paid (root i) (ray i) col₀ init₀ (mov₀ i)
        (row₀ K₂) K₂ α (Y i) () N R τ) ∧
      Live.Active (Y i) c.S.grading () a.R.length c.buffer pad cap (root i)
        (row₀ K₂) K₂ size₀ law₀ (bits x.ρ) (letters i τ) τ ∧
      ∀ (W : Reader Λ) (D₀ : ℕ),
        Experiment.Rectified Q W Δ₀ (bits x.ρ) (fun N => Experiment.reach m₀ (D₀*N) 1)
          (fun N => (Y i).trial ((groupedReader W Δ₀ m₀).sensor.draw (normalizedLaw Q))
            (box (Experiment.reach m₀ (D₀*N) 1)) () (stop (D₀*N))) τ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
