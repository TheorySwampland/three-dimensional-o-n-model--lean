module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Budget

/-! Choose the two measured cost margins and the envelope on one small positive interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session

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
    {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    (a : x.Session)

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

structure Budget (a : x.Session) (H χ c fee C₀ Z : ℝ) (M K₀ k₁ : ℕ) (θ : Wide) where
  U : Type
  [finite : Fintype U]
  [nonempty : Nonempty U]
  [measurable : MeasurableSpace U]
  [singleton : MeasurableSingletonClass U]
  J : Word Λ m₀ → Law U
  b : U → Λ
  G : Balance.Book (Word Λ m₀) U
  track : Balance.Track Λ x.route J b G
  stages : List (Stage (Word Λ m₀ × U))
  aligned : Matches stages J G
  disclosure : Disclosure (b ∘ Prod.snd) stages
  canonical : Canonical Λ x.route J stages
  pair : Seed.Single.Pair ν m₀ stages.length x.η χ c
  f : Funding hν track stages pair x.v.interior 1 a.b
    (2*max (Seed.Cap.Square.price K₀ m₀) C₀ + 12) fee
  depth : f.rates.M+1 = M
  capacity : f.rates.L = Translation.Packet.capacity H
  upper : f.rates.η ≤ 1
  cost : f.rates.C = 1
  terminal : f.rates.F = Z+1
  T₁ : ℝ
  η₁ : ℝ
  ρ : ℝ
  C₁ : ℝ
  γ : ℝ
  broad : 4 ≤ T₁
  positive : 0 < η₁
  radius : 0 < ρ
  small : T₁^2*ρ < 1
  paid : f.Combined S p Q Δ₀ k₁ T₁ η₁ ρ C₁ γ
  margins : ∀ d : ℕ, ∃ y ≥ (1:ℝ), ∃ R > (0:ℝ),
    ∀ r₀ ∈ Set.Ico (0:ℝ) R, Initial.Margin d (Physical.Stationary.amount pair.menu + k₁)
        (Activation.Record.ceiling θ) (Initial.goal c pair.menu.error) y r₀ ∧
      Initial.Margin d C₁ (Activation.Record.ceiling θ) γ y r₀ ∧
      Real.exp r₀ ≤ 3/2 ∧ y*r₀ ≤ 1

attribute [instance] Budget.finite Budget.nonempty Budget.measurable Budget.singleton

variable {a} {H χ c fee C₀ Z : ℝ} {M K₀ k₁ : ℕ} {θ : Wide}
    (B : Budget a H χ c fee C₀ Z M K₀ k₁ θ)

theorem Budget.prices (d w : ℕ) :
    ∃ y ≥ (1:ℝ), ∀ δ > (0:ℝ), ∃ r₀ ∈ Set.Ioo (0:ℝ) δ, ∃ K > (0:ℝ),
      Initial.Margin d (Physical.Stationary.amount B.pair.menu + k₁)
        (Activation.Record.ceiling θ) (Initial.goal c B.pair.menu.error) y r₀ ∧
      Initial.Margin d B.C₁ (Activation.Record.ceiling θ) B.γ y r₀ ∧
      Real.exp r₀ ≤ 3/2 ∧ y*r₀ ≤ 1 ∧ Translation.Packet.allowance m₀ H*K ≤ 1 ∧
      2*w*(Translation.Packet.allowance m₀ H*K) ≤ r₀ := by
  obtain ⟨y,hy,R,hR,hpay⟩ := B.margins d
  refine ⟨y,hy,?_⟩
  intro δ hδ
  obtain ⟨r₀,hr,hb⟩ := exists_between (lt_min hδ hR)
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hb
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hpay r₀ ⟨hr.le,hr₂⟩
  obtain ⟨K,hK,he,hk,_⟩ := envelope_budget m₀ H w 0 hr one_pos
  exact ⟨r₀,⟨hr,hr₁⟩,K,hK,h₁,h₂,h₃,h₄,he,hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session
end
