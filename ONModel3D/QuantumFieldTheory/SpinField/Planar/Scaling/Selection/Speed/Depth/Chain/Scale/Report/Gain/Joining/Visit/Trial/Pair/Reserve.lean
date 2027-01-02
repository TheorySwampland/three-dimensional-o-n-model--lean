module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Reader.Demand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Reader.Price

/-! Quote a rate for each candidate before installing the later template. Recover the same earlier budget at its actual weak width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial

open Critical Filter MeasureTheory NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Ladder (tri)
open Chain.Scale.Cap.Physical (Layout CutWidths)
open Equator.Law (dimension)
open Network.Eliminate (low)
open Network.Flow (Spectrum Wide)
open Selection.Letter.Packet.Field.Annulus.Symmetry (sector)
open Chain.Scale.Report.Gain.Joining
open Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit (weakQuote outerProtection preWeak)
open scoped Classical Topology

set_option maxHeartbeats 3800000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 250000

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
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {σ : ℝ} {k k₀ M : ℕ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}
    [FiniteDimensional ℝ (low Q (dimension p Q) 3)]

local notation "sp₀" => Spectrum.measured hν hS hp hw hQ
local notation "trial" => MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A

variable {x₀ : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k₀}
    {q : Calibration.Parent.Seed.Orbit.Quote (Spectrum.measured hν hS hp hw hQ)}

open Seed.Cap.Occupied.Quote (Demand)
open Radial.Magnetic.Word.Restore.Product (earlierRate)

variable {H χ c fee C₀ v₀ μ₁ gap S₀ : ℝ} {K₀ : ℕ} {θ : Wide}
    {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}

def Ledger.reserve (ω₁ : CutWidths L.a σ) (G : Demand sp₀)
    (b : ∀ α : ℝ, 0 < α → α ≤ 1 → x₀.Ledger H χ c fee C₀ α K₀ θ v₀ μ₁ gap S₀)
    (P : ∀ {α : ℝ}, x₀.Ledger H χ c fee C₀ α K₀ θ v₀ μ₁ gap S₀ → 0 < α → α ≤ 1 → Demand sp₀) : Demand sp₀ :=
  fun t d u U =>
    let α := templateRate ω₁ G t d u U
    let hα := templateRate_pos ω₁ G t d u U
    let hα' := templateRate_small ω₁ G t d u U
    let v := b α hα hα'
    P v hα hα' t d u U * v.square.price

local notation "quote₀" => Seed.Cap.Occupied.Quote.issue sp₀ (Seed.Cap.Occupied.Quote.basic sp₀)

theorem Ledger.selected (G : Demand sp₀)
    (b : ∀ α : ℝ, 0 < α → α ≤ 1 → x₀.Ledger H χ c fee C₀ α K₀ θ v₀ μ₁ gap S₀)
    (P : ∀ {α : ℝ}, x₀.Ledger H χ c fee C₀ α K₀ θ v₀ μ₁ gap S₀ → 0 < α → α ≤ 1 → Demand sp₀)
    (a : x.Paired q 1026) (r : a.Authority)
    (hμ : a.R.μ.val = preWeak a.pair.t.frame (a.pair.bid quote₀).width ω.outer σ)
    (hpaid : reserve ω G b P a.pair.t a.B.d a.B.u (outerProtection L.A (L.a*a.previous)) ≤ r.m.cost) :
    let U := outerProtection L.A (L.a*a.previous)
    let α := earlierRate |G a.pair.t a.B.d a.B.u U| a.R.μ.val a.pair.t.frame.ratio.val
    ∃ hα : 0 < α, ∃ hα' : α ≤ 1, ∃ v : x₀.Ledger H χ c fee C₀ α K₀ θ v₀ μ₁ gap S₀,
      P v hα hα' a.pair.t a.B.d a.B.u U * v.square.price ≤ r.m.cost := by
  let U := outerProtection L.A (L.a*a.previous)
  let α := templateRate ω G a.pair.t a.B.d a.B.u U
  have h₁ := templateRate_pos ω G a.pair.t a.B.d a.B.u U
  have h₂ := templateRate_small ω G a.pair.t a.B.d a.B.u U
  have h : ∃ hα : 0 < α, ∃ hα' : α ≤ 1, ∃ v : x₀.Ledger H χ c fee C₀ α K₀ θ v₀ μ₁ gap S₀,
      P v hα hα' a.pair.t a.B.d a.B.u U * v.square.price ≤ r.m.cost :=
    ⟨h₁,h₂,b α h₁ h₂,hpaid⟩
  have he : α = earlierRate |G a.pair.t a.B.d a.B.u U| a.R.μ.val a.pair.t.frame.ratio.val :=
    templateRate_eq ω G a.pair.t a.B.d a.B.u U a.R.positive hμ
  rw [he] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
