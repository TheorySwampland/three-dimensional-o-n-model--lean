module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Settled

/-! A single physical program records a small ball on every leg it encounters. It is independent of which sites will later be declared passive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000

def legs (δ : ℝ) (X : Finset Site) :=
  ((contact δ A.stage.contact hs hc hw r X).add
    (drift δ G u r X A.stage.drift hw A.stage.drift_one)).add
    (shell δ A.stage.shell (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.shell_small))
      (RealArc.shell_law e s hK hc v h hs) hw A.stage.shell_one X)

def seamRow (δ : ℝ) (X : Finset Site) :=
  seam δ A.expansion A.positive A.law hw A.one X

def E (δ : ℝ) (hD : MeasurableSet D) (X : Finset Site) :
    Bare G u r X a₀ θ (Stage.rate G T b r d M + m₁) :=
  ((legs A h hs hw δ X).add (volumeRow A h hs hb hw hD X)).add (seamRow A hw δ X)

theorem E_natural (δ : ℝ) (hD : MeasurableSet D) (X : Finset Site) :
    (E A h hs hb hw δ hD X).Natural := by
  unfold E legs seamRow
  apply Bare.Natural.add
  · apply Bare.Natural.add
    · apply Bare.Natural.add
      · apply Bare.Natural.add
        · apply natural_contact
        apply natural_drift
      apply natural_shell
    exact volumeRow_natural A h hs hb hw hD X
  apply natural_seam

theorem legs_retag (δ : ℝ) (X : Finset Site) :
    Retags δ (legs A h hs hw δ X) (onLegs A h hs hw X) := by
  unfold legs onLegs
  exact ((retain_contact δ A.stage.contact hs hc hw r X).add
    (retain_drift δ G u r X A.stage.drift hw A.stage.drift_one)).add
    (retain_shell δ A.stage.shell
      (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.shell_small))
      (RealArc.shell_law e s hK hc v h hs) hw A.stage.shell_one X)

theorem seam_retag (δ : ℝ) (X : Finset Site) :
    Retags δ (seamRow A hw δ X) (Trace.correction A hw X) :=
  retain_seam δ A.expansion A.positive A.law hw A.one X

theorem E_forget (δ : ℝ) (hD : MeasurableSet D) (X : Finset Site)
    (a : Wide) (j : ℕ) (w : Fiber G u r X) (f : Table.Map (Fiber G u r X)) :
    N.eval _ ((E A h hs hb hw δ hD X).run a j w) (N.pre Prod.snd measurable_snd f) =
    N.eval _ ((A.bare h hs hb hw hD X).run a j w) (N.pre Prod.snd measurable_snd f) := by
  simp only [E,decomposed A h hs hb hw hD X,Bare.add,map_add,_root_.add_apply,
    (legs_retag A h hs hw δ X).forget a j w f,(seam_retag A hw δ X).forget a j w f]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
