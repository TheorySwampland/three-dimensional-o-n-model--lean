module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic.Admission

/-! Lift the calibrated rows from the outer parameter and pass to the real input on the diagonal experiment. -/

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

namespace Funding

theorem grant (hd : ∀ᶠ n in atTop, Tendsto (fun j => d₀ (n,j)) atTop atTop)
    (hp : Panel ν L β r κ η o u σ h ht d₀ p x)
    (hr : r.kernel = rule hc 0)
    (hdis : Disclosure (b ∘ Prod.snd) s) (hcan : Canonical A r J s)
    (hb : 2*(D*|τ|) ≤ P.menu.allowance)
    (hu : P.menu.Tested (s := s) r e.rules o u h ht d₀ p)
    (hl : Seed.Single.Tested (s := s) P.menu r o u h ht d₀ p)
    (hS : IsRawField v) (hf : F ≠ 0) (hq : Q ∈ clusterLaws ν v F)
    (hW : Tight W) (hpl : Translation.Placement (normalizedLaw Q) (groupedReader W Δ m)
      (fun n => install (o n)) T)
    (hB : 0 < B) (hsize : ∀ᶠ n in atTop, ((T n).zone.card:ℝ)+1 ≤ B^n)
    (hw : Weights T U₁) (hg : ∀ a, AnalyticAt ℂ (U₁ a) 0)
    (ha : Translation.Quadratic.Ready T τ) (hN : f.rates.M ≤ N)
    (hdens : (Profile.model (u := Pixels.samples p σ h ht S d₀)
      hν e.lift.rules x).Density t l₀ C)
    {X : Type} {V Z : ℝ} (hR : f.rates.η ≤ V) (hF : f.rates.F = Z+1)
    (hχ : Precision.Charts X T τ r.kernel id (fun i => rule (e.series.interior i) 0)
      y.strict f.rates.L (f.rates.M+1) V f.rates.C Z) :
    Admits f.rates ν β K t s q := by
  obtain ⟨hs,hm⟩ := f.payments e hd hp hr hdis hcan hb hu hl
  exact Profile.quadratic_admission (x := y) (a := f.rates)
    (u := Pixels.samples p σ h ht S d₀) (y := x) e.lift hN hr hdis hp.rotations
    hS hf hq (Reading.grouped_tight hW Δ m) hpl h hB hsize hw hg ha ht hp.prior
    (Pixels.zones p σ h ht S d₀) (Pixels.prices p σ h ht S d₀) f.uniform hp.boxes hp.axis hs hdens
      hm hR hF hχ

end Funding

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
