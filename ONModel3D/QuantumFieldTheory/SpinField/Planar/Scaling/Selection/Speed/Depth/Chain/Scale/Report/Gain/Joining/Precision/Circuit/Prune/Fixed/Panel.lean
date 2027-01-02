module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed.Finance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.PanelPaid

/-! Generate the initial joint annular estimate on the actual panel with only fixed-support terminal credit. -/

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

open Shield.Raw.Gate (low_rate floorAt floorAt_pos)
open Shield.Frontier.Letter.Physical.TreeLaw (Rules)
open Shield.Cascade.Placement (Payable)
open Shield.Lattice (Menu)
open Real (exp log)

variable {T₁ H θ : ℝ} {ι : Type} {l : Filter ι} [l.NeBot]
    {u : ι → Sample A m} {D₀ : ι → Rules A m} {x : ∀ j, Profile ν r κ η (u j).depth}
    {β : Group3 →* Equiv.Perm A} {q : Letters A} {y : Base β K q}
    (f : Funding hν t s P hc L κ C fee)

open Translation.Placement (install tests bundle)
open Recovery.Smooth.Exterior.Ball (values)
variable {σ : SpinConfiguration 2} {S : ℕ → ℕ} {W : Reader A}
    {U₁ : Word A m → ℂ → ℂ} {T : ℕ → Tilt (Word A m)} {δ D τ : ℝ}
    {decoder : Decoder Index A} {outer₀ : ∀ n, Outer (normalizedLaw Q)
      (groupedReader W Δ m) n (S n) (T n).zone}
    {h : ∀ n, (T n).Disk δ D} {ht : |τ| < δ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    {R : Calibration.Adjustment A E m j} {q₀ : Law A}
    {a : ℕ × ℕ → Pixels A} {y₀ : ∀ i : ℕ × ℕ, Profile ν r κ η i.2}
    {C₁ γ : ℝ} {k : ℕ}
local notation "l₀" => (atTop.curry atTop : Filter (ℕ × ℕ))

set_option maxHeartbeats 2300000 in
theorem Funding.panel_words {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (e : Installed f.cap R q₀ β N (atTop : Filter ℕ))
    (sc : Product.Scheme P.menu H T₁ θ) (hP : sc.Allows (Product.strength α))
    (pay : Payable hν Q Δ m k χ (Product.strength α) H T₁ θ C₁ γ)
    (hW : Tight W) (hs : Tendsto S atTop atTop)
    (hdec : ∀ ω, decoder.law (values tests ω) = W.law ω)
    (hdecode : ∀ n z hz ho, (outer₀ n z hz ho).decoder = bundle Δ m decoder)
    (hbase : ∀ n, (T n).base = (install (outer₀ n)).draw (normalizedLaw Q))
    (hpanel : Panel ν L β r κ η outer₀ decoder σ h ht Prod.snd a y₀)
    (hr : r.kernel = rule y.interior 0)
    (hdis : Disclosure (b ∘ Prod.snd) s) (hcan : Canonical A r J s)
    (hb : 2*(D*|τ|) ≤ P.menu.allowance)
    (hU : P.menu.Tested (s := s) r e.rules outer₀ decoder h ht Prod.snd a)
    {d : ℕ} {b₀ y₁ r₀ : ℝ} (hγ : Initial.Margin d C₁ b₀ γ y₁ r₀)
    (hexp : exp r₀ ≤ 3/2)
    (hu : UpperSeries (normalizedLaw Q) r e.rules outer₀ decoder h ht f.floor χ b₀ r₀ y₁ d k)
    (hi : Preliminary f.rates l₀ (Sample.family r.kernel (Pixels.samples a σ h ht S Prod.snd)
      hν e.lift.rules) t s e.lift.series q f.floor) :
    Product.Paid q T₁ (f.testFloor H T₁ α) (T₁*(2*(T₁^4)⁻¹)) α ∧
      (∃ C > (0:ℝ), Passage.Collar q f.rates.depth (f.rates.d/2) C) ∧
      (0 < N → Passage.covers r q f.rates.d
        (Passage.Cover.price f.rates.depth f.rates.d f.rates.E)) := by
  have : ((atTop : Filter ℕ).curry (atTop : Filter ℕ)).NeBot := by
    refine ⟨fun hv => ?_⟩
    have hh : ∀ᶠ _ in (atTop : Filter ℕ).curry (atTop : Filter ℕ), False := by
      rw [hv]
      trivial
    exact (eventually_curry_iff.mp hh).exists.choose_spec.exists.choose_spec
  have he (w : Word A m) (j : A) : f.floor ≤ (r.kernel w).mass j / 2 := by
    rw [hr]
    exact f.paid _ _
  have ha := Menu.panel_available hν (.of_forall fun _ => tendsto_id)
    hpanel t P.menu e hr f.positive f.small he f.allowance hb hU
  refine f.first_paid hα hα' sc hP y.strict hdis hcan ha ?_ hi
  exact pay t h ht hW hs hdec hdecode hbase f.positive f.small
    (fun w j => by linarith only [f.positive,he w j]) hγ hexp hu a σ hpanel.full

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
