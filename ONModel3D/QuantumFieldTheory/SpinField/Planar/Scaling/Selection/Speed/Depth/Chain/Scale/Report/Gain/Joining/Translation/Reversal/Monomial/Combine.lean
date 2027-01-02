module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Transfer

/-! Restore the factors at the touched sites after each pinned observation. This keeps the original numerator and the same unmarked vacuum. -/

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

def combine (M : Finset Site) (F : Test A) (L : (↥M → A) → ℂ → Finset Site → ℂ)
    (t : ℂ) (X : Finset Site) :=
  ∑ p, ((F (Translation.complete M p) : ℂ) * touch T M p t) * L p t X

theorem combine_regular (hd : T.Disk δ K) {z : ℂ} (hz : z ∈ ball (0:ℂ) δ)
    (hL : ∀ p, Local z T.zone (L p)) :
    Local z T.zone (combine T M F L) := by
  intro X hx
  exact analyticAt_fun_sum _ fun p _ => (analyticAt_const.mul
    (touch_analytic T hd hz p)).mul (hL p X hx)

theorem combine_axis (hM : M ⊆ T.zone) (hf : Reads M F)
    (hL : ∀ p, ∀ᶠ t : ℝ in 𝓝[≠] 0, Normalize.total T.zone (L p) t = conditioned T M p t / α t) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, Normalize.total T.zone (combine T M F L) t =
      Normalize.numerator T F t / α t := by
  filter_upwards [eventually_all.mpr hL] with t ht
  rw [Normalize.total,split_numerator T hM hf,sum_div]
  simp only [combine]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum,mul_div_assoc,← ht p]
  rfl

theorem combine_represents (hd : T.Disk δ K) (hs : s ≤ δ)
    (hM : M ⊆ T.zone) (hf : Reads M F)
    (ha : ∀ p, ∀ z ∈ ball (0:ℂ) s, Local z T.zone (L p))
    (hL : ∀ p, ∀ᶠ t : ℝ in 𝓝[≠] 0, Normalize.total T.zone (L p) t = conditioned T M p t / α t) :
    Normalize.Represents T.zone s α (Normalize.numerator T F) (combine T M F L) :=
  ⟨fun _ hz => Normalize.numerator_regular T F hd (ball_subset_ball hs hz),
    fun _ hz => combine_regular T hd (ball_subset_ball hs hz) (fun p => ha p _ hz),
    combine_axis T hM hf hL⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
