module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Local.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Local.Buffer

/-! The two annular experiments can choose their heights separately and later pay for any sufficiently small installed error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial

open Critical Filter MeasureTheory NonGaussian
open Chain.Scale.Report.Gain.Joining
open Equator.Law (dimension)
open Network
open Network.Flow (Spectrum Wide)
open Network.Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Ladder (tri)
open Chain.Scale.Cap.Physical (Layout Modes)
open Radial.Magnetic.Word
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hQ : Q ∈ clusterLaws ν S p} {hw : Equator.Rigid.Measured ν S p}
    [FiniteDimensional ℝ (low Q (dimension p Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension p Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀}

open Chain.Scale.Cap.Physical (CutWidths)

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}

set_option maxHeartbeats 2200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

variable [FiniteDimensional ℝ (low Q (dimension p Q) 3)]
    (x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k)

open Meet.Restart.Tagged (reader)
open Recovery.Letter.Restart.Symmetry (bits)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Joining.History (Matches Stage Disclosure)
open Chain.Scale.Report.Gain.Joining.Passage.Cover (Canonical)
open Radial.Magnetic.Word.Restore.Product (Paid)
open UniqueCFT.Report (Law)
open Experiment (Visits Funding)
open Shield.Frontier.Letter
open Reference

local notation "m₀" => tri (L.a*k)
local notation "Λ" => (A × Tag.Bits)
local notation "Δ₀" => dimension p Q
local notation "Δ₁" => ((width m₀:ℝ)^Δ₀)
local notation "Z₀" => Lookup.letters hν S x.h x.ψ x.ξ x.g m₀ Δ₁ x.t x.D 1
local notation "V₀" => reader x.h x.ψ x.ξ

open Shield.Frontier.Letter.Physical.TreeLaw.Stop (envelope_budget)

open Equator.Rigid (normalizedLaw)
open Translation (Weights)
open Translation.Placement (install)
open Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied (Restores two doubled saved)
open Physical.Stationary.Measured (UpperSeries LowerSeries)
open Physical.TreeLaw (Marginals)

variable {x} {H χ c fee C₀ α : ℝ} {K₀ : ℕ} {θ : Wide}
    (B : x.FirstBudget H χ c fee C₀ α K₀ θ)
open Activation.Record (ceiling)

theorem FirstBudget.scaled (hβ : 1 < (width m₀:ℝ)) (d : ℕ) :
    Experiment.Scaled m₀ H (fun y r₀ =>
      Initial.Margin d (Physical.Stationary.amount B.pair.menu + B.k₁)
        (ceiling θ) (Initial.goal c B.pair.menu.error) y r₀ ∧
      Initial.Margin d B.C₁ (ceiling θ) B.γ y r₀ ∧
      Real.exp r₀ ≤ 3/2 ∧ y*r₀ ≤ 1) := by
  obtain ⟨y,hy,h⟩ := B.prices d 0
  refine Experiment.scaled hβ ⟨y,hy,?_⟩
  intro δ hδ
  obtain ⟨r₀,hr,_,_,h₁,h₂,h₃,h₄,_⟩ := h δ hδ
  exact ⟨r₀,hr,h₁,h₂,h₃,h₄⟩

variable {B} {T₂ α₂ : ℝ} (β : B.Buffer T₂ α₂)

theorem FirstBudget.Buffer.scaled (hβ : 1 < (width m₀:ℝ)) (d : ℕ) :
    Experiment.Scaled m₀ H (fun y r₀ =>
      Initial.Margin d (Physical.Stationary.amount B.pair.menu + B.k₁)
        (ceiling θ) (Initial.goal c B.pair.menu.error) y r₀ ∧
      Initial.Margin d β.C₂ (ceiling θ) β.γ₂ y r₀ ∧
      Real.exp r₀ ≤ 3/2 ∧ y*r₀ ≤ 1) := by
  obtain ⟨y,hy,h⟩ := β.prices d 0
  refine Experiment.scaled hβ ⟨y,hy,?_⟩
  intro δ hδ
  obtain ⟨r₀,hr,_,_,h₁,h₂,h₃,h₄,_⟩ := h δ hδ
  exact ⟨r₀,hr,h₁,h₂,h₃,h₄⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
