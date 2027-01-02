module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Coefficient

/-! All five operations have the same real evaluation at every representative inside the common disk. -/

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

open Filter
open scoped Topology
open Residue (Expands)

theorem paired (δ : ℝ) (hD : MeasurableSet D) {a : Wide} (ha : a₀.val ≤ a.val)
    {z : ℝ} (hz : A.stage.Small z) (hρ : ‖z‖ < (A.ρ:ℝ))
    (hr : Stage.Admissible e s v (t+z))
    (hm : Seam.Accepts G u r a₀ c (A.D (t+z)) (Seam.Actual.all e s v (t+z)))
    (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X))
    (V' : Site → Values)
    (hP : ∀ y, Slot.price G a.val y.2.val * P y =
      Transfer.amount c y.2.val * V' y.1 y.2.val) :
    RootPair (E A h hs hb hw δ hD X) z a c w P (response e s v b δ D (t+z) a w V') := by
  unfold E legs response
  apply RootPair.add
  · apply RootPair.add
    · apply RootPair.add
      · apply RootPair.add
        · exact contacts δ a hs hc e s.motor v A.stage.contact hw z hz.1 hr.2 w P V' hP
        exact drifts δ a A.stage.drift A.stage.drift_one hw z hz.2.1 w P V' hP
      exact shells A h hs hw δ ha z w P V' hP hz hr
    exact RealArc.bulk_read e s hc v h hs hb ha hw A.stage.bulk_one
      (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small))
      z hz.2.2.2 hr.1 hD A.stage.bulk w P V' hP
  exact marks A hw δ ha z w P V' hP hρ hm

theorem forward (δ : ℝ) (hD : MeasurableSet D) :
    ∀ᶠ z in 𝓝 (0:ℝ), ∀ {a : Wide}, a₀.val ≤ a.val → ∀ {X : Finset Site}
      (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X)) (V' : Site → Values),
      (∀ y, Slot.price G a.val y.2.val * P y =
        Transfer.amount c y.2.val * V' y.1 y.2.val) →
        RootPair (E A h hs hb hw δ hD X) z a c w P (response e s v b δ D (t+z) a w V') := by
  have ht : Tendsto (fun z : ℝ => t+z) (𝓝 0) (𝓝 t) := by
    simpa only [Pi.add_apply,id_eq,add_zero] using!
      ((continuous_const (y := t)).add continuous_id).tendsto (0:ℝ)
  have hρ : ∀ᶠ z in 𝓝 (0:ℝ), ‖z‖ < (A.ρ:ℝ) :=
    (continuous_norm.tendsto (0:ℝ)).eventually
      (gt_mem_nhds (by rw [norm_zero]; exact A.positive))
  filter_upwards [A.stage.small,hρ,ht.eventually A.local_read] with z hz hρ' hv a ha
  exact fun {_} => paired A h hs hb hw δ hD ha hz hρ' hv.1 hv.2

theorem reported_expands (δ : ℝ)
    (hD : MeasurableSet D) {a : Wide} (ha : a₀.val ≤ a.val)
    (w : Fiber G u r X) (f : Table.Map (Site × Fiber G u r X)) :
    Expands (fun z => reported e s v b δ D a w f (t+z))
      (fun j => Slot.price G a.val w.val * N.eval _ ((E A h hs hb hw δ hD X).run a j w) f) := by
  filter_upwards [forward A h hs hb hw δ hD] with z hz
  exact hz ha w f (Component.net c a f) (net_pay hc a f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
