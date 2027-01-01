module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Positive

/-! Recover the finite observed ratio on a retained subset using the full unmarked pressure. Both measurements use the same observation law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.TrialSignal

open Reference Finset Network Network.Flow
open scoped Classical
open Route.Trace (Kernels)
open Shield.Zoom (Columns)
open Translation (Tilt Positive)
open Translation.Attach (sheet)
open Translation.Reversal (evaluate)
open Translation.Reversal.Normalize (Factored byVacuum)
open Reference (entries)

variable {A : Type} [Fintype A] [MeasurableSpace A] [Nonempty A] [MeasurableSingletonClass A]
    {T : Tilt A} {t : ℝ} {U : Finset Site} {g g₀ : Finset Site → ℂ}
    {κ I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {η θ a b : Wide} {B C K u r : ℝ}
    {p : Columns A F u r θ} {z : Z}
    {P : Kernels I Z F u r T.zone η θ B C K}
    {R : Reading (Label.State I Z F u r T.zone)}
    {ha : η.val < a.val} {hab : a.val < b.val} {hb : b.val < θ.val}

local notation "α₀" => uncharged (b := b) T z R t
local notation "D₀" => trialRead T p z P R (ha.trans hab) hb

theorem denominator_ne (ht : Positive T t) : T.partition t ≠ 0 := by
  have he : T.partition t = (Reflect.Readout.expect T.base (Translation.weight T t):ℂ) := by
    simp only [Tilt.partition,Translation.scan,ht.real,integral_complex_ofReal,
      Reflect.Readout.expect]
  rw [he]
  exact Complex.ofReal_ne_zero.mpr (ht.partition T.base).ne'

theorem uncharged_ne
    (h : TrialSignal T p z P R ha hab hb (entries T.base T.zone) T.zone t)
    (ht : Positive T t) (hg : Factored T.zone t α₀ (D₀ T.zone t) g) :
    α₀ ≠ 0 :=
  hg.nonzero h.partition (denominator_ne ht)

variable {κ' I' Z' : Type} [Fintype I'] [DecidableEq I'] [Fintype Z']
    {F' : Frame κ'} {η' θ' a' b' : Wide} {B' C' K' u' r' : ℝ}
    {p' : Columns A F' u' r' θ'} {z' : Z'}
    {P' : Kernels I' Z' F' u' r' T.zone η' θ' B' C' K'}
    {R' : Reading (Label.State I' Z' F' u' r' T.zone)}
    {ha' : η'.val < a'.val} {hab' : a'.val < b'.val} {hb' : b'.val < θ'.val}
    {law : (↥T.zone → A) → ℝ}

local notation "L₀" => trialRead T p' z' P' R' (ha'.trans hab') hb'

theorem ratio
    (h : TrialSignal T p z P R ha hab hb (entries T.base T.zone) T.zone t)
    (l : TrialSignal T p' z' P' R' ha' hab' hb' law U t)
    (ht : Positive T t) (hg : Factored T.zone t α₀ (D₀ T.zone t) g) :
    (∑ w, (law w:ℂ) * sheet T t U w) / T.partition t =
      Translation.Reversal.evaluate (t:ℂ) (byVacuum α₀ (L₀ U t)) T.zone / Translation.Reversal.evaluate (t:ℂ) g T.zone :=
  hg.ratio h.partition (h.uncharged_ne ht hg) (l.read U Subset.rfl)

theorem comparison
    (h : TrialSignal T p z P R ha hab hb (entries T.base T.zone) T.zone t)
    (l : TrialSignal T p' z' P' R' ha' hab' hb' law U t)
    (hg : Factored T.zone t α₀ (D₀ T.zone t) g)
    (hg₀ : Factored T.zone t α₀ (D₀ ∅ t) g₀) :
    α₀ ≠ 0 ∧
    ((∑ w, (law w:ℂ) * sheet T t U w) / T.partition t).re =
      (Translation.Reversal.evaluate (t:ℂ) (byVacuum α₀ (L₀ U t)) T.zone / Translation.Reversal.evaluate (t:ℂ) g T.zone).re ∧
    (∑ w, law w) =
      (Translation.Reversal.evaluate (t:ℂ) (byVacuum α₀ (L₀ ∅ t)) T.zone / Translation.Reversal.evaluate (t:ℂ) g₀ T.zone).re ∧
    byVacuum α₀ (L₀ U t) ∅ = byVacuum α₀ (L₀ ∅ t) ∅ := by
  refine Translation.Reversal.Normalize.comparison hg hg₀ h.partition h.free (l.read U Subset.rfl)
    ?_ (l.same_empty Subset.rfl (empty_subset _))
  simpa only [Complex.ofReal_sum,sheet,prod_empty,Pi.one_apply,mul_one] using
    l.read ∅ (empty_subset _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.TrialSignal
end
