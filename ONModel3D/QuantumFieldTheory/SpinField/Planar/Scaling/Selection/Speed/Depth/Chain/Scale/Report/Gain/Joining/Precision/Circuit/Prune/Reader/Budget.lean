module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Price.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Repeat
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence
import Mathlib.Tactic.Linarith

/-! Choose the entire physical leg budget from the earlier trial, before the new template or any new field parameter is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial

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
open Precision.Seed.Bare.Rooted (FieldPrint FieldChart)
open Calibration.Parent.Seed
open Chain.Scale.Cap.Physical (Modes period_basis)
open Acceleration.Start.Realization.Probe (Driven)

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
    {x₀ : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k₀}


open Radial.Magnetic.Word.Restore
open Packet.Signed.Restart (Columns)

local notation "Λ" => (A × Tag.Bits)
structure SquareBudget (x₀ : trial k₀) (T₁ η ρ : ℝ) where
  exponent : ℝ
  positive : 0 < exponent
  remainder : ℝ
  nonneg : 0 ≤ remainder
  scale : ℝ
  bound : 0 < scale
  cost : ℝ
  lower : 0 ≤ cost
  charge : ∀ {I : Type} {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
      {P : I → FieldLaw 2} {d₁ : I → ℝ} {q₁ : I → Letters Λ}
      {H : I → Reference.Source} {T : I → Reference.Table Λ}
      {M : Seminorm ℝ (SpinTest 2)} {k : I → Critical.Interaction.Kernel 2}
      {N : ℕ} {v₀ c₀ D₀ : ℝ},
    Columns l Q Δ₀ x₀.v (rebase Q x₀.c (reader x₀.h x₀.ψ x₀.ξ)) P d₁ q₁ H T →
    0 < v₀ → (∀ᶠ i in l, ∃ C > (0:ℝ), Passage.Collar (q₁ i) N v₀ C) →
    (∀ᶠ i in l, Spherical.Physical Q M c₀ (H i) (P i) (k i) (d₁ i)) →
    (∀ᶠ i in l, k i 2 ![0,0] ![0,Pi.single 0 1] = 1) →
    (∀ᶠ i in l, Product.Paid (q₁ i) T₁ η ρ D₀) →
    ∃ W : I → Reader Λ, ∀ᶠ i in l,
      Product.Markov (P i) ∧ Product.Squares (P i) (W i) (d₁ i) T₁ D₀ cost ∧
        ∃ ℓ > (0:ℝ), 2/ℓ ≤ scale ∧
          SiteData.Close (P i) (W i) (d₁ i) (Packet.probe Q x₀.c x₀.ψ) ℓ exponent remainder

theorem squareBudget (x₀ : trial k₀) {T₁ η ρ : ℝ}
    (ht : 4 ≤ T₁) (hη : 0 < η) (hρ : 0 < ρ) (ha : T₁^2*ρ < 1) :
    Nonempty (x₀.SquareBudget T₁ η ρ) := by
  obtain ⟨σ₁,hσ₁,R,hR,F,hF,B,hB,h⟩ := selected_squares hp hQ x₀.visits
    x₀.evidence.1 x₀.witness x₀.cell x₀.valid x₀.active x₀.probe sp₀ ht hη hρ ha
  exact ⟨⟨σ₁,hσ₁,R,hR,F,hF,B,hB,h⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
