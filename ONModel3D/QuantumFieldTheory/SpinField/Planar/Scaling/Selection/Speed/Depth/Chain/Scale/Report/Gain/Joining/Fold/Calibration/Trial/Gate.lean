module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Session
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Combined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Projected

/-! Apply the common chart and its two price bounds to the actual session and its tagged symmetry. -/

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

def taggedVisits : Visits hν S p Q Δ₀ x.c 1 (bits x.ρ) x.v.K V₀ x.v.W x.route Z₀ a.b x.η := by
  rw [← x.witness.action]
  exact a.visits

open Meet.Terminal (rule)
open Equator.Rigid (normalizedLaw)
open Translation (Tilt Weights)
open Translation.Placement (install)
open Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied (Restores two doubled saved)
open Physical.Stationary.Measured (UpperSeries LowerSeries)
open Physical.TreeLaw (Marginals)

variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {J : Word (A × Tag.Bits) (tri (L.a*k)) → Law U} {b : U → A × Tag.Bits}
    {G : Balance.Book (Word (A × Tag.Bits) (tri (L.a*k))) U}
    {u : Balance.Track (A × Tag.Bits) x.route J b G}
    {s : List (Stage (Word (A × Tag.Bits) (tri (L.a*k)) × U))}
    {χ c fee C₀ Z : ℝ} {K₀ M : ℕ}
    {P : Seed.Single.Pair ν (tri (L.a*k)) s.length x.η χ c}
    (f : Funding hν u s P x.v.interior 1 a.b
      (2*max (Seed.Cap.Square.price K₀ (tri (L.a*k))) C₀ + 12) fee)
    {k₁ D₀ : ℕ} {T₁ η₁ ρ C₁ γ τ δ D : ℝ}
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {l : ℕ} {R : Calibration.Adjustment (A × Tag.Bits) E' (tri (L.a*k)) l}
    {p₀ : Law (A × Tag.Bits)}

set_option maxHeartbeats 2600000 in
theorem admit_tagged (h : f.Combined S p Q Δ₀ k₁ T₁ η₁ ρ C₁ γ)
    (e : Experiment.Installed f.cap R p₀ (bits x.ρ) M (atTop : Filter ℕ))
    {w : Letters Λ} (y : Chain.Scale.Report.Gain.Joining.Spectrum.Base (bits x.ρ) x.v.K w)
    {T : ℕ → Translation.Tilt (Word Λ m₀)} (hD₀ : 0 < D₀)
    (z : Experiment.Rectified Q x.v.W Δ₀ (bits x.ρ) (fun n => Experiment.reach m₀ (D₀*n) 1) T τ)
    (hd : ∀ n, (T n).Disk δ D) (ht : |τ| < δ)
    (hdis : Disclosure (b ∘ Prod.snd) s) (hcan : Canonical Λ x.route J s)
    (hb : 2*(D*|τ|) ≤ P.menu.allowance)
    {d : ℕ} {b₀ y₀ r₀ : ℝ}
    (hprice : Initial.Margin d (Physical.Stationary.amount P.menu + k₁) b₀
      (Initial.goal c P.menu.error) y₀ r₀)
    (hprice₂ : Initial.Margin d C₁ b₀ γ y₀ r₀) (hexp : Real.exp r₀ ≤ 3/2)
    (hu : UpperSeries (normalizedLaw Q) x.route e.rules z.outer
      a.taggedVisits.probes.final hd ht f.floor χ b₀ r₀ y₀ d k₁)
    (hl : Marginals x.route e.rules z.outer a.taggedVisits.probes.final →
      LowerSeries (normalizedLaw Q) x.route z.outer
        a.taggedVisits.probes.final hd ht f.floor χ b₀ r₀ y₀ d k₁)
    {U₁ : Word Λ m₀ → ℂ → ℂ} (hw₁ : Weights T U₁)
    {Φ : ℕ → Translation.Test (Word Λ m₀) → ℂ → ℂ} {w₀ : ℝ}
    (hguide : Translation.Interior.Guide Φ w₀)
    (hjoint : Translation.Interior.Consistent Φ T τ) (hτ : |τ| < w₀/2)
    (hk : 2 ≤ K₀)
    (hpair : ∀ v R, ∀ᶠ n in atTop, ∀ U, Restores U (install (z.outer n)) (T n) Δ₀ v R K₀ →
      Nonempty (Seed.Cap.Pairing ((T n).partition τ).re
        ((two U doubled (T n) (normalizedLaw Q) Δ₀ (saved (T n) v R K₀)).partition τ).re C₀ R))
    {H : ℝ} (hM : f.rates.M+1 = M) (hL : f.rates.L = Translation.Packet.capacity H)
    (hη : f.rates.η ≤ 1) (hC : f.rates.C = 1) (hF : f.rates.F = Z+1)
    (hχ : Precision.Charts Site T τ x.route.kernel id (fun i => Meet.Terminal.rule (e.series.interior i) 0)
      y.strict (Translation.Packet.capacity H) M 1 1 Z) :
    Experiment.Admits f.rates ν x.v.U.letter x.v.K u s w ∧ Paid w T₁ η₁ ρ 1 := by
  let _ := a.live
  have hN := (Nat.le_succ _).trans_eq hM
  obtain ⟨ξ,_⟩ := (Eventually.of_forall (f := ae (ν : Measure (SpinConfiguration 2)))
    (fun _ => True.intro)).exists
  have hW := x.v.actual.inside.tight x.v.actual.narrow.le
  have hsup := Seed.Cap.Occupied.supplied (Experiment.reach_tendsto P.menu.positive hD₀ 1)
    hk (Experiment.Reading.grouped_tight hW Δ₀ m₀) z.outer hd ht hpair
  rw [x.witness.action]
  refine h (X := Site) e y a.taggedVisits x.visits hW
    ξ hD₀ z hd ht hdis hcan hb hprice hprice₂ hexp hu hl hw₁ hguide hjoint hτ
    hN hk hsup rfl hη hF ?_
  rw [hM,hL,hC]
  exact hχ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session
end
