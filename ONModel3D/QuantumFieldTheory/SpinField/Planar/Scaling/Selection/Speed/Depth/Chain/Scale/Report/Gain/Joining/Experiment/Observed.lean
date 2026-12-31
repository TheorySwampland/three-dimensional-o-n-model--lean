module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Boxes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Prior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Charts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Real

/-! On the real disk the laboratory weights coincide with the analytic
ones. The geometric restart and the energy estimate use one seed model. -/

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
    {T : ℕ → Tilt (Word A m)} {δ₀ D₀ w B τ : ℝ} {g : Word A m → ℂ → ℂ}
    {c : Seed.Controls} {L start j : ℕ} {C M : ℝ}

theorem observed (hS : IsRawField S) (hf : F ≠ 0) (hq : Q ∈ clusterLaws ν S F)
    (hu : Tight Y) (h : Placement (normalizedLaw Q) Y P T)
    (ht : ∀ n, (T n).Disk δ₀ D₀) (hb : 0 < B)
    (hc : ∀ᶠ n in atTop, ((T n).zone.card:ℝ)+1 ≤ B^n)
    (hw : Weights T g) (ha : Translation.Attach.Charts T w)
    (hw₀ : 0 < w) (hδ : w ≤ δ₀)
    (hr : ∀ n, ∀ z ∈ ball (0:ℂ) w,
      Reduction single (T n).zone (Translation.Vacuum.initial (T n) z) (average (T n)))
    (hs : |τ| < w/2)
    (hp : Sample.Prior u ν r.kernel T)
    (hv : ∀ᶠ n in atTop, ∀ᶠ j in atTop, (T n).zone ⊆ (u (n,j)).layout.leaf)
    (hpay : ∀ᶠ n in atTop, ∀ᶠ j in atTop, ∀ z a, (u (n,j)).prices.factor z a =
      (1 + (T n).u z.val a τ).re)
    (h₀ : Uniform ν m L κ C start j M d c)
    (h₁ : Boxes u y (atTop.curry atTop)) (h₂ : OnAxis u y (atTop.curry atTop) L)
    (h₃ : (model (u := u) hν D y).Screen t (atTop.curry atTop) start j M d)
    (h₄ : (model (u := u) hν D y).Density t (atTop.curry atTop) C) :
    Seeded (Sample.family r.kernel u hν D) (atTop.curry atTop) t c := by

  have h₅ := covers (u := u) hν D y (h₁.expands hν D) h₁.chart.central
  have h₆ := h₀ _ t h₅ h₃ h₄ (h₂.model_radius hν D)
  obtain ⟨ha₁,ha₂⟩ := ha.estimates hw₀ hδ ht hr
  have hz : ∀ᶠ n in atTop, Translation.Positive (T n) τ :=
    .of_forall fun n => (ht n).positive (hs.trans_le ((half_le_self hw₀.le).trans hδ))
  exact seeded (a := (model (u := u) hν D y).readings t) hS hf hq h hu ht hb hc hw ha₁ ha₂ hs
    (hp.approximates t (h₁.expands hν D) hv) (priced hz hv hpay) hz h₆

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
