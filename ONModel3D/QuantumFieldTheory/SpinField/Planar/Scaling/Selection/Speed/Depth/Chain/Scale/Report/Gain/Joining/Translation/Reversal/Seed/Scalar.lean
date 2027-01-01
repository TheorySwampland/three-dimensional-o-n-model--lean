module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Value

/-! Identify the original denominator, numerator and free total. The two price selections evaluate on their common full zone. -/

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

variable {κ : Type} {F : Frame κ} {η θ a b : Wide} {B : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (G : Route.Body I Z F u r Z₀.zone η θ B K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t L δ δ₀ c₀ : ℝ} {U : Finset Site}
    (ha : η.val < a.val) (hab : a.val < b.val) (hb : b.val < θ.val)

variable {Ω J V : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype V] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → J → Law V}
    {q : Law (J → V)} {g : (J → V) → ℝ}

variable {Z₀ b₀ z P R ha hab hb}
open Reference (entries)
open Translation.Attach (sheet)
open Translation.Vacuum (average)
open Translation.Reversal (evaluate)

namespace TrialSignal

theorem same_empty {law : (↥Z₀.zone → A) → ℝ}
    (h : TrialSignal Z₀ b₀ z P R ha hab hb law U t)
    {V V' : Finset Site} (hV : V ⊆ U) (hV' : V' ⊆ U) :
    trialRead Z₀ b₀ z P R (ha.trans hab) hb V t ∅ =
      trialRead Z₀ b₀ z P R (ha.trans hab) hb V' t ∅ :=
  (h.vacant _ hV).trans (h.vacant _ hV').symm

variable [MeasurableSingletonClass A]

theorem partition
    (h : TrialSignal Z₀ b₀ z P R ha hab hb (entries Z₀.base Z₀.zone) Z₀.zone t) :
    Z₀.partition t = Translation.Reversal.evaluate (t:ℂ) (trialRead Z₀ b₀ z P R (ha.trans hab) hb Z₀.zone t)
      Z₀.zone := by
  rw [Translation.Vacuum.start,Translation.Vacuum.single_eq]
  exact h.read _ Subset.rfl

theorem free
    (h : TrialSignal Z₀ b₀ z P R ha hab hb (entries Z₀.base Z₀.zone) U t) :
    Translation.Reversal.evaluate (t:ℂ) (trialRead Z₀ b₀ z P R (ha.trans hab) hb ∅ t) Z₀.zone = 1 := by
  rw [← h.read _ (empty_subset _),← Z₀.partition_zero,Translation.Vacuum.start,
    Translation.Vacuum.single_eq]
  have he (i : Site) : Translation.Vacuum.initial Z₀ 0 i = 0 := by
    funext w
    simp [Translation.Vacuum.initial,Z₀.zero]
  change average Z₀ (sheet Z₀ t ∅) = _
  simp only [sheet,prod_empty,he,add_zero,prod_const_one]

omit [MeasurableSingletonClass A] in
theorem numerator {f : Translation.Test A}
    (h : TrialSignal Z₀ b₀ z P R ha hab hb (markedLaw Z₀ f) Z₀.zone t) :
    Translation.Reversal.Normalize.numerator Z₀ f t =
      Translation.Reversal.evaluate (t:ℂ) (trialRead Z₀ b₀ z P R (ha.trans hab) hb Z₀.zone t) Z₀.zone := by
  rw [Translation.Reversal.Normalize.numerator,← marked_value]
  simpa only [valueAt,Pi.one_apply,Complex.ofReal_one,one_mul] using h.read _ Subset.rfl

end TrialSignal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
