module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Radius

/-! Read every subset of charged positions through one signal. The output at the empty set is independent of that subset. -/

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

variable (law : (↥Z₀.zone → A) → ℝ)

def uncharged (t : ℝ) : ℂ :=
  series R b (vacuum b (Route.Body.initial I z F u r Z₀.zone)) t

structure TrialSignal (U : Finset Site) (t : ℝ) : Prop where
  account : ∀ V ⊆ U, ((record P).tighten (ha.trans hab) hb).Account
    (atoms Z₀ 1 V (spread Z₀ (b₀.source I z Z₀.zone)) t) tracked measurable_tracked
    (signal Z₀ R) t
  read : ∀ V ⊆ U, (∑ w, (law w:ℂ) * Translation.Attach.sheet Z₀ t V w) =
    Translation.Reversal.evaluate (t:ℂ)
      (trialRead Z₀ b₀ z P R (ha.trans hab) hb V t) Z₀.zone
  vacant : ∀ V ⊆ U, trialRead Z₀ b₀ z P R (ha.trans hab) hb V t ∅ = uncharged (b := b) Z₀ z R t

theorem trial_signal
    (d : Crops (record P) tracked (Label.start z,∅,unit F u r Z₀.zone))
    (h : ∀ a i w f, N.eval _ ((record P).run a i w) (N.pre forget measurable_forget f) =
      N.eval _ (G.record.run a i (forget w)) f)
    (hE : (G.record.tighten ha (hab.trans hb)).Decoupled R c₀ μ Q g)
    (hq : Base μ Q q δ₀) (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (hu : U ⊆ Z₀.zone) (ht : Z₀.Disk δ L) (hz : |t| < δ)
    (hc : TrialFee Z₀ b₀ P ha hab hb δ₀ L t)
    (ho : Observes Z₀ b₀ z R U law) :
    TrialSignal Z₀ b₀ z P R ha hab hb law U t := by
  have ha' := ha.trans hab
  have hr : ∀ i w, (Z₀.u i w t).im = 0 := fun i w =>
    (Z₀.real i w).on_disk (ht.smooth i w) hz
  have hh (V : Finset Site) (hv : V ⊆ U) := graph_account Z₀ b₀ z P G R d ha hab hb h
    hE hq hg (hv.trans hu) ht hz hc.forward hc.reverse
  refine ⟨hh,fun V hv => ?_,fun _ hv => trial_vacuum Z₀ b₀ z P R d ha' hb (hv.trans hu) t⟩
  exact measured_read Z₀ b₀ z P R law (hv.trans hu) hr
    (fun _ hy => ho _ (hy.trans hv)) ha' hb (hh V hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
