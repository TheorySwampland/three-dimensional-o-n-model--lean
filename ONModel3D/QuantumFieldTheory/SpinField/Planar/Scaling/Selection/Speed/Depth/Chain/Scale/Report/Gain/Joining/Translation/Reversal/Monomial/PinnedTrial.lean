module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Trial

/-! Obtain the pinned physical germ directly from the trial signal with all unmarked prices retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Filter Metric Reference
open Reflect.Readout (Reads)
open Shield.Frontier.Letter.Activation.Record (forgetWord)
open Translation.Attach (sheet)
open scoped Classical Topology
variable {A : Type} [MeasurableSpace A] [Nonempty A]
    {X M : Finset Site} (T : Tilt A) {F : Test A} {δ K s : ℝ}
variable [Fintype A] {L : (↥M → A) → ℂ → Finset Site → ℂ} {α : ℝ → ℂ}

open Shield.Frontier.Letter.Activation
open Record (Reading TrialSignal trialRead)
open Route.Trace (Kernels)
open Shield.Zoom (Columns)
open Network Network.Flow

variable {κ I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    {G : Frame κ} {η θ a b : Wide} {B C H u r : ℝ}
    {q : Columns A G u r θ} {z : Z}
    {P : Kernels I Z G u r T.zone η θ B C H}
    {R : Reading (Label.State I Z G u r T.zone)}
    {ha : η.val < a.val} {hab : a.val < b.val} {hb : b.val < θ.val}

theorem pinned_axis (p : ↥M → A)
    (h : ∀ᶠ t : ℝ in 𝓝[≠] 0, TrialSignal T q z P R ha hab hb
      (pin T M p) (T.zone \ M) t)
    (he : ∀ X ⊆ T.zone, ∀ᶠ t : ℝ in 𝓝[≠] 0, L p t X =
      (t:ℂ)^X.card * (trialRead T q z P R (ha.trans hab) hb (T.zone \ M) t X / α t)) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, Normalize.total T.zone (L p) t = conditioned T M p t / α t := by
  filter_upwards [h,(eventually_all_finset T.zone.powerset).mpr
    (fun X hX => he X (mem_powerset.mp hX))] with t ht hv
  rw [conditioned,ht.read _ Subset.rfl,Normalize.total,Translation.Reversal.evaluate,sum_div]
  refine sum_congr rfl fun X hX => ?_
  rw [hv X hX,smul_eq_mul,mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
