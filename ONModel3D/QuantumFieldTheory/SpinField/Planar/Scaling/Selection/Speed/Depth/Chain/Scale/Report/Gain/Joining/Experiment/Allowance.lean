module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Grant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Measured.Panel

/-! Fix the common lower and upper continuation margins before varying the price or the sequence of outer charts. -/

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

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open Critical
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)
open Translation.Placement (Outer Decoder Index)
open Reading (Panel groupedReader)
variable {β : Group3 →* Equiv.Perm A} {Q : FieldLaw 2}
    {W : Reader A} {Δ δ D τ : ℝ}
    {T : ℕ → Tilt (Word A m)} {S : ℕ → ℕ} {d₀ : ℕ × ℕ → ℕ}
    {o : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (S n) (T n).zone}
    {u : Decoder Index A} {σ : SpinConfiguration 2}
    {h : ∀ n, (T n).Disk δ D} {ht : |τ| < δ}
    {p : ℕ × ℕ → Pixels A} {x : ∀ j, Profile ν r κ η (d₀ j)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : ℕ} {R : Calibration.Adjustment A E m l} {q₀ : Law A}
    (f : Funding hν t s P hc L κ C fee)
    (e : Installed f.cap R q₀ β N (atTop : Filter ℕ))
local notation "l₀" => (atTop.curry atTop : Filter (ℕ × ℕ))

open Translation.Placement (install)
open Meet.Restart (Tight)
open Translation (Weights)
open Spectrum (Base)
variable {v : LatticeFamily} {F : RealTest} {U₁ : Word A m → ℂ → ℂ}
    {B : ℝ} {q : Letters A} {y : Base β K q}

open Shield.Frontier.Letter
open Shield.Frontier.Letter.Physical.Stationary (amount)
open Shield.Frontier.Letter.Physical.Stationary.Measured (UpperSeries LowerSeries)
open Translation.Placement (tests bundle)
open Recovery.Smooth.Exterior.Ball (values)
open Real (exp)

structure PaidSeries (P : Seed.Single.Pair ν m s.length η χ c)
    (r : Tier.Route A (Word A m)) (K₀ : ℕ → ℕ → Site → Word A m → Law A)
    (o : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (S n) (T n).zone)
    (u : Decoder Index A) (h : ∀ n, (T n).Disk δ D) (ht : |τ| < δ) : Prop where
  paid : ∃ κ₁ y r₀ B₀ : ℝ, ∃ d k : ℕ,
    0 < κ₁ ∧ κ₁ ≤ 1 ∧ (∀ w z, κ₁ ≤ (r.kernel w).mass z) ∧
    Initial.Margin d (Physical.Stationary.amount P.menu + k) B₀ (Initial.goal c P.menu.error) y r₀ ∧
    exp r₀ ≤ 3/2 ∧
    UpperSeries (normalizedLaw Q) r K₀ o u h ht κ₁ χ B₀ r₀ y d k ∧
    LowerSeries (normalizedLaw Q) r o u h ht κ₁ χ B₀ r₀ y d k

theorem Funding.series (hr : r.kernel = rule hc 0) (d k : ℕ) {B₀ : ℝ} (hb : 0 ≤ B₀) :
    ∃ y : ℝ, 1 ≤ y ∧ ∃ R₀ > (0:ℝ), ∀ r₀ ∈ Set.Ico (0:ℝ) R₀,
    ∀ (T : ℕ → Tilt (Word A m)) (o : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m)
      n (S n) (T n).zone) (u : Decoder Index A) (h : ∀ n, (T n).Disk δ D) (ht : |τ| < δ),
      UpperSeries (normalizedLaw Q) r e.rules o u h ht f.floor χ B₀ r₀ y d k →
      LowerSeries (normalizedLaw Q) r o u h ht f.floor χ B₀ r₀ y d k →
      PaidSeries (s := s) P r e.rules o u h ht := by
  obtain ⟨y₀,hy,R₀,hR,hx⟩ := Shield.Frontier.Letter.Physical.Stationary.allowance
    (s := s) P.menu d k hb
  refine ⟨y₀,hy,R₀,hR,fun r₀ hh T o u h ht hu hl =>
    ⟨f.floor,y₀,r₀,B₀,d,k,f.positive,f.small,?_,(hx _ hh).1,(hx _ hh).2,hu,hl⟩⟩
  intro w z
  rw [hr]
  exact (f.paid w z).trans (half_le_self ((rule hc 0 w).positive z).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
