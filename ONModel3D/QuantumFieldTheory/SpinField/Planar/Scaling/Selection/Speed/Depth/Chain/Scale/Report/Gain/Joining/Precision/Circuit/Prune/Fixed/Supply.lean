module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Inputs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Inputs

/-! Construct the calibrated path and its finite-word limit before requesting a comparison uniform in the number of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Filter Finset MeasureTheory Reference Carrier

open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
open Carrier.Balance (Book)
open Carrier.Tier (Slim Respects)

open scoped Classical Topology

open Spectrum (Base)
open StatisticalMechanics NonGaussian

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m j j₀ L₀ M N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {q : Letters A} {p : Letters (Word A m)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ι : Type} {l : Filter ι}
    {f : Family ι A ν m} {κ δ : ℝ}

open Growth.Private (Budget frame)
open Joining.Projection (costAt)
open Real (exp)

variable {a : Rates} {y : Base β K q} {z : Calibration.Series β y.interior N a.H}

open Precision.Circuit.Prune.Fixed (Approximation)
open Translation (Tilt Positive Approximates)

def Preliminary (a : Rates) (l : Filter ι) (f : Family ι A ν m) (t : Balance.Track A r J b G)
    (s : List (Stage (Word A m × U))) (z : Calibration.Series β hc N a.H)
    (q : Letters A) (κ : ℝ) : Prop :=
  ∃ δ p, Nonempty (Supply l f t z s 0 0 a.depth
    (Seed.Floor.constant A m a.seed.κ) κ δ a.d a.E p) ∧
    Screens f l t s a.depth a.d a.E ∧
    Contact.Words atTop (laws z r.kernel p) q

local notation "L₁" => (atTop.curry atTop : Filter (ℕ × ℕ))

set_option maxHeartbeats 1900000 in
theorem supply_words (a : Rates) (y : Base β K q)
    {f : Family (ℕ × ℕ) A ν m} {z : Calibration.Series β y.interior N a.H}
    (hr : r.kernel = rule y.interior 0) (hs : History.Disclosure (b ∘ Prod.snd) s)
    (he : f.Expands L₁) (ht : f.Turns L₁ β) (hc : f.Calibrated L₁ z)
    (hseed : Seeded f L₁ t a.seed) (hd : Screens f L₁ t s a.depth a.d a.E)
    (hκ : 0 < κ) (hfloor : ∀ w j, κ ≤ (r.kernel w).mass j / 2)
    {T : ℕ → Tilt (Word A m)} {τ : ℝ}
    (ha : Approximates T (fun j => (f.volume t j).unweighted))
    (hprice : Priced f T τ) (hp : ∀ᶠ n in atTop, Positive (T n) τ)
    {X : Type} (hm : 1 < (width m:ℝ)) (hM : 0 < M)
    (hw : Approximation X T τ r.kernel (fun i => rule (z.interior i) 0) y.strict a.L M a.C) :
    Preliminary a L₁ f t s z q κ := by
  have : (L₁).NeBot := by
    refine ⟨fun h => ?_⟩
    have hj : ∀ᶠ _ in L₁, False := by rw [h]; trivial
    exact (eventually_curry_iff.mp hj).exists.choose_spec.exists.choose_spec
  obtain ⟨_,_,_,δ,hδ,hf⟩ := History.uniform_records t
  have hb : Budget t s K y.interior δ a.d a.E := ⟨hr,hs,hδ,hf,a.rate,a.cost⟩
  obtain ⟨g,hg,p,hh,ha₀⟩ := hseed
  obtain ⟨_,hp₀,_⟩ := hg.initial ha₀
  let w : Supply L₁ f t z s 0 0 a.depth (Seed.Floor.constant A m a.seed.κ) κ δ a.d a.E p :=
    ⟨g,ha₀,hh,Seed.Floor.constant_pos a.seed.floor m,hp₀,y.respects,hκ,hfloor,hb,he,ht,hc,
      first _ hs a.large hd.first hd.last,hd.guards _ hs a.large,hd.intervals⟩
  exact ⟨δ,p,⟨w⟩,hd,hw.observable hm hM a.size a.small a.cap g he ha hprice hp w.evolution.path⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
