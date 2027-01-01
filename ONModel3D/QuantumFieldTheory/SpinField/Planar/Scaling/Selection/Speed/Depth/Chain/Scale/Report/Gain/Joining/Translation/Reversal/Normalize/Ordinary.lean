module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Nonzero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Scalar

/-! One actual finite trial provides the physical partition and the auxiliary unit probe, with the same moving kernels and the same vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.TrialSignal

open Reference Finset Network Network.Flow Filter Metric
open scoped Classical Topology
open Route.Trace (Kernels)
open Shield.Zoom (Columns)
open Translation (Tilt)
open Translation.Reversal (evaluate Local)
open Translation.Reversal.Normalize (Represents partition_regular numerator numerator_regular)
open Reference (entries)

variable {A : Type} [Fintype A] [MeasurableSpace A] [Nonempty A] [MeasurableSingletonClass A]
    {T : Tilt A} {s δ L : ℝ} {G : ℂ → Finset Site → ℂ}
    {κ I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {η θ a b : Wide} {B C K u r : ℝ}
    {p : Columns A F u r θ} {z : Z}
    {P : ℝ → Kernels I Z F u r T.zone η θ B C K}
    {R : ℝ → Reading (Label.State I Z F u r T.zone)}
    {ha : η.val < a.val} {hab : a.val < b.val} {hb : b.val < θ.val}

local notation "α₀" => (fun t : ℝ => uncharged (b := b) T z (R t) t)
local notation "D₀" => (fun t : ℝ => trialRead T p z (P t) (R t) (ha.trans hab) hb)

theorem represents_free {U : Finset Site}
    (h : ∀ᶠ x : ℝ in 𝓝 0, TrialSignal T p z (P x) (R x) ha hab hb (entries T.base T.zone) U x)
    (hn : ∀ᶠ x : ℝ in 𝓝 0, α₀ x ≠ 0)
    (hG : ∀ z, G z ∅ = 1)
    (hg : ∀ z ∈ ball (0:ℂ) s, Local z T.zone G)
    (hw : ∀ X ⊆ T.zone, X.Nonempty → ∀ᶠ x : ℝ in 𝓝 0,
      G x X = (x:ℂ)^X.card * (D₀ x ∅ x X / α₀ x)) :
    Represents T.zone s α₀ (fun _ => 1) G :=
  .free (u := fun x => D₀ x ∅ x) (h.mono fun _ hx => hx.free)
    (h.mono fun _ hx => hx.vacant _ (empty_subset _)) hn hG hg hw

theorem represents_partition
    (h : ∀ᶠ x : ℝ in 𝓝 0, TrialSignal T p z (P x) (R x) ha hab hb (entries T.base T.zone) T.zone x)
    (hd : T.Disk δ L) (hs : s ≤ δ)
    (hn : ∀ᶠ x : ℝ in 𝓝 0, α₀ x ≠ 0)
    (hG : ∀ z, G z ∅ = 1)
    (hg : ∀ z ∈ ball (0:ℂ) s, Local z T.zone G)
    (hw : ∀ X ⊆ T.zone, X.Nonempty → ∀ᶠ x : ℝ in 𝓝 0,
      G x X = (x:ℂ)^X.card * (D₀ x T.zone x X / α₀ x)) :
    Represents T.zone s α₀ T.partition G :=
  .ordinary (u := fun x => D₀ x T.zone x) (fun _ hz => partition_regular T hd (ball_subset_ball hs hz))
    (h.mono fun _ hx => hx.partition) (h.mono fun _ hx => hx.vacant _ Subset.rfl) hn hG hg hw

omit [MeasurableSingletonClass A] in
theorem represents_numerator {f : Translation.Test A} {α : ℝ → ℂ}
    (h : ∀ᶠ x : ℝ in 𝓝 0, TrialSignal T p z (P x) (R x) ha hab hb (markedLaw T f) T.zone x)
    (hd : T.Disk δ L) (hs : s ≤ δ)
    (hg : ∀ z ∈ ball (0:ℂ) s, Local z T.zone G)
    (hw : ∀ X ⊆ T.zone, ∀ᶠ x : ℝ in 𝓝[≠] 0,
      G x X = (x:ℂ)^X.card * (D₀ x T.zone x X / α x)) :
    Represents T.zone s α (Translation.Reversal.Normalize.numerator T f) G :=
  .of_div (u := fun x => D₀ x T.zone x)
    (fun _ hz => numerator_regular T f hd (ball_subset_ball hs hz))
    hg ((h.mono fun _ hx => hx.numerator).filter_mono nhdsWithin_le_nhds) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.TrialSignal
end
