module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Admission
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.AdmitPanel

/-! The real panel grants admission from central comparisons alone. Its screens, density, payments and observable charts stay on the original law. -/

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

theorem Funding.admit_interior [(Chain.axis ν v F Q m L).NeBot]
    (hS : IsRawField v) (hf : F ≠ 0) (hq : Q ∈ clusterLaws ν v F)
    (hj : (Meet.Restart.joint hν v F Q scale).NeBot) (hm : 0 < m)
    (sy : System Q Δ) (hW : Tight W) (hs : Tendsto S atTop atTop)
    (σ : SpinConfiguration 2) (hc₀ : Charted vis reg T τ)
    (h : ∀ n, (T n).Disk δ D) (ht : |τ| < δ)
    (hdis : Disclosure (b ∘ Prod.snd) s) (hcan : Canonical A r J s)
    (hb : 2*(D*|τ|) ≤ P.menu.allowance)
    (hp : PaidSeries (s := s) P r e.rules (reg.adjust hc₀.zone) vis.probes.final h ht)
    (hB : 0 < B) (hsize : ∀ᶠ n in atTop, ((T n).zone.card:ℝ)+1 ≤ B^n)
    (hw : Weights T U₁)
    {Φ : ℕ → Translation.Test (Word A m) → ℂ → ℂ} {w₀ : ℝ}
    (hguide : Translation.Interior.Guide Φ w₀)
    (hjoint : Translation.Interior.Consistent Φ T τ) (hτ : |τ| < w₀/2)
    (hN : f.rates.M ≤ N)
    (hdens : f.DensityAt e vis reg σ hc₀ h ht)
    {X : Type} {V Z : ℝ} (hR : f.rates.η ≤ V) (hF : f.rates.F = Z+1)
    (hχ : Precision.Charts X T τ r.kernel id (fun i => rule (e.series.interior i) 0)
      y.strict f.rates.L (f.rates.M+1) V f.rates.C Z) :
    Admits f.rates ν β K t s q := by
  obtain ⟨a,y₀,ha₀,hy₀⟩ := vis.charted reg σ hS hf hq hj hm sy hW hs h ht hc₀
  have hbase (n : ℕ) : (T n).base = (install (reg.adjust hc₀.zone n)).draw (normalizedLaw Q) := by
    rw [reg.install_adjust hc₀.zone n,hc₀.base]
  obtain ⟨h₁,h₂⟩ := hp.checks t vis.probes.last
    (fun n z hz ho => reg.decode n z ((hc₀.zone n) ▸ hz) ho) hbase Prod.snd a
  obtain ⟨hs',hm'⟩ := f.payments e (.of_forall fun _ => tendsto_id)
    ha₀ vis.kernel hdis hcan hb h₁ h₂
  exact Profile.interior_admission (x := y) (a := f.rates)
    (u := Pixels.samples a σ h ht S Prod.snd) (y := y₀) e.lift hN vis.kernel hdis ha₀.rotations
    hS hf hq (Reading.grouped_tight hW Δ m) (reg.placement hc₀.zone hs hW hc₀.base)
    h hB hsize hw hguide hjoint hτ ht ha₀.prior
    (Pixels.zones a σ h ht S Prod.snd) (Pixels.prices a σ h ht S Prod.snd)
    f.uniform ha₀.boxes ha₀.axis hs' (hdens a y₀ ha₀ hy₀) hm' hR hF hχ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
