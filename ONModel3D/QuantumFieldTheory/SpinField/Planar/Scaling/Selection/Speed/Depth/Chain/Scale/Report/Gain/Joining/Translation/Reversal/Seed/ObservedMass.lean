module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Origin

/-! At the physical center only the empty support contributes. Its value recovers the original mean of the measured test. -/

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
    [Fintype V] {μ : Measure Ω} {Q : Ω → J → Law V}
    {q : Law (J → V)} {g : (J → V) → ℝ}
open Physical.TreeLaw (observed_zero)
variable {Z₀ b₀ z P R ha hab hb}
    {law : (↥Z₀.zone → A) → ℝ}

theorem TrialSignal.observed_mass
    (h : TrialSignal Z₀ b₀ z P R ha hab hb law U 0)
    (hE : (G.record.tighten ha (hab.trans hb)).Decoupled R c₀ μ Q g)
    (hq : Base μ Q q δ₀) :
    ∑ w, law w = q.mean g := by
  have h₀ := h.read ∅ (empty_subset U)
  simp only [Translation.Attach.sheet,prod_empty,Pi.one_apply,mul_one,
    ← Complex.ofReal_sum,Complex.ofReal_zero] at h₀
  rw [Translation.Reversal.evaluate,
    sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))] at h₀
  · rw [card_empty,pow_zero,one_smul,h.vacant _ (empty_subset _),uncharged] at h₀
    exact (Complex.ofReal_injective h₀).trans
      ((observed_zero (w := Route.Body.initial I z F u r Z₀.zone) (hE.front hab hb.le)
        (G.vacant z).1 (G.vacant z).2).trans (hq.table g))
  intro X _ hn
  rw [zero_pow (card_pos.mpr (ne_empty_iff_nonempty.mp hn)).ne',zero_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
