module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Inputs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Allowance

/-! Admission and the paid multi-annulus estimate use one set of parameters for all sufficiently small tilts. Only the central tilt and chart vary after these parameters are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open MeasureTheory Filter Reference StatisticalMechanics NonGaussian Carrier
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open History (Stage Disclosure)
open Passage.Cover (Canonical)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m N L : ℕ} {κ η χ c fee C : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} {s : List (Stage (Word A m × U))}
    {t : Balance.Track A r J b G} {P : Seed.Single.Pair ν m s.length η χ c}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}

open Critical
open Equator.Rigid (normalizedLaw)
open Translation (Tilt Weights)
open Translation.Placement (Outer Decoder Index)
open Reading (Panel groupedReader)
open Meet.Restart (Tight)
open Spectrum (Base)
open Shield.Frontier.Letter
open Real (exp)
open Selection.Letter.Packet.Field.Radial (System)
open Physical.Stationary.Measured (UpperSeries LowerSeries)
open Physical.TreeLaw (Marginals)
open Depth.Radial.Magnetic.Word.Restore

variable {v : LatticeFamily} {F : RealTest} {Q : FieldLaw 2} {Δ : ℝ}

def Funding.Combined (f : Funding hν t s P hc L κ C fee)
    (v : LatticeFamily) (F : RealTest) (Q : FieldLaw 2) (Δ : ℝ)
    (k : ℕ) (T₁ η₁ ρ C₁ γ : ℝ) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l N : ℕ} {R : Calibration.Adjustment A E m l} {q₀ : Law A}
    {β : Group3 →* Equiv.Perm A}
    (e : Installed f.cap R q₀ β N (atTop : Filter ℕ))
    {q : Letters A} (y : Base β K q)
    {scale : Spacing} {V₀ W : Reader A} {w : ℕ → Letters A}
    (vis : Visits hν v F Q Δ scale L β K V₀ W r w κ η)
    [(Chain.axis ν v F Q m L).NeBot],
    (Meet.Restart.joint hν v F Q scale).NeBot → Tight W →
    ∀ (_σ : SpinConfiguration 2) {D₀ M₀ : ℕ} {δ D τ : ℝ} {T : ℕ → Tilt (Word A m)},
    0 < D₀ → ∀ (z : Rectified Q W Δ β (fun n => reach m (D₀*n) M₀) T τ)
    (h : ∀ n, (T n).Disk δ D) (ht : |τ| < δ),
    Disclosure (b ∘ Prod.snd) s → Canonical A r J s →
    2*(D*|τ|) ≤ P.menu.allowance →
    ∀ {d : ℕ} {b₀ y₀ r₀ : ℝ},
    Initial.Margin d (Physical.Stationary.amount P.menu + k) b₀
      (Initial.goal c P.menu.error) y₀ r₀ →
    Initial.Margin d C₁ b₀ γ y₀ r₀ → exp r₀ ≤ 3/2 →
    UpperSeries (normalizedLaw Q) r e.rules z.outer
      vis.probes.final h ht f.floor χ b₀ r₀ y₀ d k →
    (Marginals r e.rules z.outer vis.probes.final →
      LowerSeries (normalizedLaw Q) r z.outer
        vis.probes.final h ht f.floor χ b₀ r₀ y₀ d k) →
    ∀ {U₁ : Word A m → ℂ → ℂ}, Weights T U₁ →
    ∀ {Φ : ℕ → Translation.Test (Word A m) → ℂ → ℂ} {w₀ : ℝ},
    Translation.Interior.Guide Φ w₀ → Translation.Interior.Consistent Φ T τ → |τ| < w₀/2 →
    f.rates.M ≤ N → ∀ {K₀ : ℕ} {C₀ : ℝ}, 2 ≤ K₀ →
    Seed.Cap.Supplied Q Δ T τ (fun n => reach m (D₀*n) M₀) z.outer K₀ C₀ →
    C = 2*max (Seed.Cap.Square.price K₀ m) C₀ + 12 →
    ∀ {X : Type} {V Z : ℝ}, f.rates.η ≤ V → f.rates.F = Z+1 →
    Precision.Charts X T τ r.kernel id (fun i => rule (e.series.interior i) 0)
      y.strict f.rates.L (f.rates.M+1) V f.rates.C Z →
    Admits f.rates ν β K t s q ∧ Product.Paid q T₁ η₁ ρ 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
