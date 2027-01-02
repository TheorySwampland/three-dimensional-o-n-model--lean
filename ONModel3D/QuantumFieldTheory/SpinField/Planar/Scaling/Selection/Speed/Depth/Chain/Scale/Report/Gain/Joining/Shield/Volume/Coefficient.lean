module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Volume.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Stage

/-! Compare the actual volume coefficients on a common real sampling filter. No analytic hypothesis on the comparison filter is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Region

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
open Acceleration.Start.Local (region)
open Network.Flow.Mark.Tree (nodes)
open scoped Topology
variable {a : Wide} {ℓ : Filter ℝ} [ℓ.NeBot] {U : Finset Site}
  {P : Table.Map (Site × Fiber G u r X)} {Q : Table.Map (Site × Fiber G u r U)}
  {k δ : ℝ} {o' : Flow.Family} {D' : Set (Flow.Family × Network.Volume.Space)}

theorem coefficient (hℓ : ℓ ≤ 𝓝[≠] 0)
    (hW : ∀ᶠ z in ℓ, Diamond.Natural G u r U (Contact.raw F o a₀ x (t+z)))
    (ha : a₀.val ≤ a.val) (n : ℕ)
    (H : Match δ a o' k P Q) (w : Fiber G u r X) (z : Fiber G u r U)
    (he : nodes z.val = nodes w.val ∪ nodes o')
    (hD : MeasurableSet D) (hD' : MeasurableSet D')
    (hz : ∀ y ∈ region r X, (z.val,y) ∈ D' ↔ (w.val,y) ∈ D) :
    Component.value (Bulk.bare hb (measured r X hD') A.stage.bulk
        (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small))
        (RealArc.bulk_law e s hc v h hs hb) hw A.stage.bulk_one U) a n Q z =
    k * Component.value (Bulk.bare hb hD A.stage.bulk
        (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small))
        (RealArc.bulk_law e s hc v h hs hb) hw A.stage.bulk_one X) a n P w := by
  have ht : Tendsto id ℓ (𝓝 (0:ℝ)) := hℓ.trans nhdsWithin_le_nhds
  have ht' : Tendsto (fun z => t+z) ℓ (𝓝 t) := by
    simpa only [add_zero,id_eq] using! (tendsto_const_nhds (x := t)).add ht
  refine terms_eq (u := fun n => Component.value (Bulk.bare hb hD A.stage.bulk
      (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small))
      (RealArc.bulk_law e s hc v h hs hb) hw A.stage.bulk_one X) a n P w)
    (v := fun n => Component.value (Bulk.bare hb (measured r X hD') A.stage.bulk
      (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small))
      (RealArc.bulk_law e s hc v h hs hb) hw A.stage.bulk_one U) a n Q z)
    hℓ ?_ n
  filter_upwards [hW,ht.eventually A.stage.small,ht'.eventually A.local_read] with q hq hq' hg
  have hr := NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small)
  have h₁ := RealArc.bulk_read e s hc v h hs hb ha hw A.stage.bulk_one hr q hq'.2.2.2
    hg.1.1 hD A.stage.bulk w P (net c a P) (net_pay hc a P)
  have h₂ := RealArc.bulk_read e s hc v h hs hb ha hw A.stage.bulk_one hr q hq'.2.2.2
    hg.1.1 (measured r X hD') A.stage.bulk z Q (net c a Q) (net_pay hc a Q)
  dsimp only at h₁ h₂
  rw [integral H h hs hb hc w.property z.property he hz hq] at h₂
  exact ⟨_,h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Region
end
