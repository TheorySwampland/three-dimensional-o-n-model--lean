module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.AdmissionFromCharts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Marginals

/-! Use the root marginals of the very panel whose finite corrections carry the measured upper estimate. -/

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

open Translation.Placement (tests bundle)
open Recovery.Smooth.Exterior.Ball (values)
open Real (exp)

open Spherical.Atlas (Resolution)
open Domain (Region)
open Selection.Letter.Packet.Field.Radial (System)
variable {scale : Spacing} {V₀ : Reader A} {w : ℕ → Letters A}
    {B₀ : Resolution} {axes : ℕ → Spacing}
    (vis : Visits hν v F Q Δ scale L β K V₀ W r w κ η)
    (reg : Region Q W Δ m vis.probes.final B₀ S axes)

open Physical.Stationary.Measured (UpperSeries LowerSeries)
open Physical.TreeLaw (Marginals marginals)

theorem Funding.paid_panel
    {z : ∀ j : ℕ × ℕ, Profile ν r κ η j.2}
    (h₀ : Panel ν L β r κ η o u σ h ht Prod.snd p z)
    (hr : r.kernel = rule hc 0) {d k : ℕ} {b₀ y₀ r₀ : ℝ}
    (hm : Initial.Margin d (Physical.Stationary.amount P.menu + k) b₀
      (Initial.goal c P.menu.error) y₀ r₀) (hexp : exp r₀ ≤ 3/2)
    (hu : UpperSeries (normalizedLaw Q) r e.rules o u h ht f.floor χ b₀ r₀ y₀ d k)
    (hl : Marginals r e.rules o u →
      LowerSeries (normalizedLaw Q) r o u h ht f.floor χ b₀ r₀ y₀ d k) :
    PaidSeries (s := s) P r e.rules o u h ht := by
  refine ⟨f.floor,y₀,r₀,b₀,d,k,f.positive,f.small,?_,hm,hexp,hu,hl (marginals t h₀ e.rules)⟩
  intro a u
  rw [hr]
  exact (f.paid a u).trans (half_le_self ((rule hc 0 a).positive u).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
