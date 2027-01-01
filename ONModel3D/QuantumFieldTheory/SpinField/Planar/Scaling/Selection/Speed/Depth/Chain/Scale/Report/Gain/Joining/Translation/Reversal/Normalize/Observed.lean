module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.SampleOrder

/-! A sampled physical trial gives the full real support estimate for the same analytic observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open UniqueCFT.Report (Law)
open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)
open Physical.TreeLaw (gross)
open Pairing (exponent)

variable {κ : Type} {F : Frame κ} {η θ a b : Wide} {B : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (G : Route.Body I Z F u r Z₀.zone η θ B K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t L δ δ₀ c₀ : ℝ} {U X : Finset Site}
    (ha : η.val < a.val) (hab : a.val < b.val) (hb : b.val < θ.val)

variable {Ω J V : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype V] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → J → Law V}
    {q : Law (J → V)} {g : (J → V) → ℝ}

open Translation.Reversal.Normalize (sampled_support)
open Scaling.Selection.Letter.Period.Magnetic (N)

variable {P G R Z₀ b₀ z ha hab hb}

theorem trial_support_sampled
    {P : ℝ → Kernels I Z F u r Z₀.zone η θ B C K}
    {G : ℝ → Route.Body I Z F u r Z₀.zone η θ B K}
    {R : ℝ → Reading (Label.State I Z F u r Z₀.zone)} {c : ℝ → ℝ}
    {α : ℝ → ℂ} {Y : ℂ → Finset Site → ℂ}
    {ℓ : Filter ℝ} [ℓ.NeBot] (hℓ : ℓ ≤ 𝓝[≠] 0)
    (hY : AnalyticAt ℂ (fun z => Y z X) 0)
    (d : ∀ᶠ t : ℝ in ℓ,
      Nonempty (Crops (record (P t)) tracked (Label.start z,∅,unit F u r Z₀.zone)))
    (h : ∀ᶠ t : ℝ in ℓ, ∀ a i w f,
      N.eval _ ((record (P t)).run a i w) (N.pre forget measurable_forget f) =
        N.eval _ ((G t).record.run a i (forget w)) f)
    (hE : ∀ᶠ t : ℝ in ℓ, ((G t).record.tighten ha (hab.trans hb)).Decoupled (R t) (c t) μ Q g)
    (hq : Base μ Q q δ₀) (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (hu : U ⊆ Z₀.zone) (hx : X ⊆ Z₀.zone) (ht : Z₀.Disk δ L)
    (hα : ∀ᶠ t : ℝ in ℓ, 1/2 < (α t).re)
    (he : ∀ᶠ t : ℝ in ℓ, Y t X = (t:ℂ)^X.card *
      (trialRead Z₀ b₀ z (P t) (R t) (ha.trans hab) hb U t X / α t)) :
    ∃ M : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖Y t X‖ ≤ M*‖t‖^X.card := by
  refine sampled_support (u := fun t => trialRead Z₀ b₀ z (P t) (R t) (ha.trans hab) hb U t X)
    (C := trial_limit (B+K) δ₀ b θ (∑ i, ‖b₀.column i‖) L Z₀.zone.card X.card)
    hℓ hY he hα ?_
  filter_upwards [d,h,hE,
    (trial_radius Z₀ b₀ ha hab hb B C K δ₀ I Z ht).filter_mono
      (hℓ.trans nhdsWithin_le_nhds)] with t hd hh hE' hf
  obtain ⟨hd⟩ := hd
  exact trial_bound Z₀ b₀ z (P t) (G t) (R t) ha hab hb hd hh hE' hq hg hu hx ht hf.1 (hf.2 _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
