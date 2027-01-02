module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Local.Install
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Local.Limit
import Mathlib.Tactic.Linarith

/-! Read the restricted charts on the common interior trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {u : (ℕ × ℕ) → Sample A m}
    {D : (ℕ × ℕ) → ℕ → Site → Word A m → Law A}

open History (Stage)
variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {J : Word A m → Law U} {b : U → A} {G : Balance.Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Balance.Track A r J b G}
    {L₀ : ℕ} {d E : ℝ} {hν : IsFreeBoundaryState betaChi ν}
    {y : ∀ j, Profile ν r κ η (u j).depth}

open Critical Reflect.Readout
open Equator.Rigid (normalizedLaw)
open Meet.Restart (Tight)
open Translation (Tilt Placement Approximates Weights)
open Translation.Vacuum (Reduction single average)
open Metric (ball)

namespace Profile

variable {S : LatticeFamily} {Q : FieldLaw 2} {F : RealTest}
    {Y : Reader (Word A m)} {P : ℕ → Reference.Sensor (Field 2) (Word A m)}
    {T : ℕ → Tilt (Word A m)} {δ₀ D₀ B τ : ℝ} {g : Word A m → ℂ → ℂ}
    {c : Seed.Controls} {L start j : ℕ} {C M : ℝ}


open Spectrum (Base)
open History (Disclosure)
open Meet.Terminal (rule)
variable {a : Rates} {q : Letters A} {K : Channel (width m) A}
    {x : Base β K q} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {q₀ : Law A} {n : ℕ} {F₀ δ : ℝ} {Z : Calibration.Adjustment A V m n}
    {cap : Capacity x.interior F₀ δ a.H}

theorem interior_localInputs (e : Installed cap Z q₀ β N (atTop.curry atTop : Filter (ℕ × ℕ)))
    (hrule : r.kernel = rule x.interior 0)
    (hdis : Disclosure (b ∘ Prod.snd) s)
    (hsym : ∀ g S, ∀ᶠ i in (atTop.curry atTop : Filter (ℕ × ℕ)), (u i).Symmetry β r.kernel g S)
    (hS : IsRawField S) (hf : F ≠ 0) (hq : Q ∈ clusterLaws ν S F)
    (hu : Tight Y) (h : Placement (normalizedLaw Q) Y P T)
    (ht : ∀ n, (T n).Disk δ₀ D₀) (hb : 0 < B)
    (hc : ∀ᶠ n in atTop, ((T n).zone.card:ℝ)+1 ≤ B^n)
    (hw : Weights T g)
    {Φ : ℕ → Translation.Test (Word A m) → ℂ → ℂ} {w₀ : ℝ}
    (hguide : Translation.Interior.Guide Φ w₀)
    (hjoint : Translation.Interior.Consistent Φ T τ) (hτ : |τ| < w₀/2)
    (hs : |τ| < δ₀)
    (hp : Sample.Prior u ν r.kernel T)
    (hv : ∀ᶠ n in atTop, ∀ᶠ j in atTop, (T n).zone ⊆ (u (n,j)).layout.leaf)
    (hpay : ∀ᶠ n in atTop, ∀ᶠ j in atTop, ∀ z a, (u (n,j)).prices.factor z a =
      (1 + (T n).u z.val a τ).re)
    (h₀ : Uniform ν m L κ C start j M d a.seed)
    (h₁ : Boxes u y (atTop.curry atTop)) (h₂ : OnAxis u y (atTop.curry atTop) L)
    (h₃ : (model (u := u) hν e.rules y).Screen t (atTop.curry atTop) start j M d)
    (h₄ : (model (u := u) hν e.rules y).Density t (atTop.curry atTop) C)
    (hd : Trimmed u y (atTop.curry atTop) hν t e.rules s a.depth a.d a.E)
    {X : Type} {R F' : ℝ} (hR : a.η ≤ R) (hF : a.F = F'+1)
    (hχ : Precision.Restricted X T τ r.kernel id (fun i => rule (e.series.interior i) 0)
      x.strict a.L a.M R a.C F') :
    LocalInputs a (Sample.family r.kernel u hν e.rules) (atTop.curry atTop) t s x e.series := by
  have hcov := covers (u := u) hν e.rules y (h₁.expands hν e.rules) h₁.chart.central
  have hsrc := h₀ _ t hcov h₃ h₄ (h₂.model_radius hν e.rules)
  have hp₀ : ∀ᶠ n in atTop, Translation.Positive (T n) τ :=
    .of_forall fun n => (ht n).positive hs
  have hseed := interior_seeded (a := (model (u := u) hν e.rules y).readings t)
    hS hf hq h hu ht hb hc hw hguide hjoint hτ
    (hp.approximates t (h₁.expands hν e.rules) hv) (priced hp₀ hv hpay) hp₀ hsrc
  have : ((atTop : Filter ℕ).curry (atTop : Filter ℕ)).NeBot := by
    refine ⟨fun hv => ?_⟩
    have hh : ∀ᶠ _ in (atTop : Filter ℕ).curry (atTop : Filter ℕ), False := by rw [hv]; trivial
    exact (eventually_curry_iff.mp hh).exists.choose_spec.exists.choose_spec
  refine e.localInputs (x := x) (a := a) hrule hdis h₁ hsym hseed hd hR hF (X := X) ?_
  have he := h₁.expands hν e.rules
  exact Precision.Restricted.observable ((model (u := u) hν e.rules y).readings t)
    he (hp.approximates t he hv) (priced hp₀ hv hpay) hp₀
    ((he.records t).prepare e.calibrated) hχ

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
