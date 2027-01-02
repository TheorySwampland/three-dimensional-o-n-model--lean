module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Payment
import Mathlib.Tactic.Ring

/-! A comparison of displays along actual punctured samples gives equality of the measured Taylor coefficients at each order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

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

open Acceleration.Start.Local (site)
open Network.Volume (Space)
open Transfer.Bulk (display)
open Transfer (amount)
variable {p : Flow.Family} {S : Set Space} {Y₀ : Site → Values}
variable (hS : Intrinsic.Sample e T t ℓ) (ha : a₀.val ≤ a.val)

include h hs hb hw hS ha

theorem matched (hD : MeasurableSet S) (hX : ∀ y ∈ S, y ∈ region r U ↔ y ∈ region r X)
    (w : Fiber G u r X) (z : Fiber G u r U)
    (h₀ : Transfer.amount c z.val = Transfer.amount c w.val * Transfer.amount c p)
    (hP : HasPrice a c p P Y₀)
    (hQ : ∀ y, Slot.price G a.val y.2.val * Q y = Transfer.amount c y.2.val * Y₀ y.1 y.2.val)
    (he : ∀ R, Diamond.Natural G u r U R →
      ∀ d : Transfer.Vector G, ∀ D : Transfer.Dual G, ∀ L : Table.Map ℕ, ∀ y ∈ S,
        site r y ∈ U → display G T b r Set.univ R Y₀ d D L z.val y =
          display G T b r Set.univ R (fun i => Cell.attach G p (Y₀ i)) d D L w.val y)
    (n : ℕ) :
    Component.value (Trace.volumeRow A h hs hb hw (region_measurable hD) U) a n Q z =
      Component.value (Trace.volumeRow A h hs hb hw (region_measurable hD) X) a n P w := by
  have ht : Tendsto id ℓ (𝓝 (0:ℝ)) := hS.punctured.trans nhdsWithin_le_nhds
  have ht' : Tendsto (fun z => t+z) ℓ (𝓝 t) := by
    simpa only [add_zero,id_eq] using! (tendsto_const_nhds (x := t)).add ht
  rw [← one_mul (Component.value _ _ _ P w)]
  refine terms_eq
    (u := fun n => Component.value (Trace.volumeRow A h hs hb hw (region_measurable hD) X) a n P w)
    (v := fun n => Component.value (Trace.volumeRow A h hs hb hw (region_measurable hD) U) a n Q z)
    hS.punctured ?_ n
  filter_upwards [hS.natural u r U,ht.eventually A.stage.small,ht'.eventually A.local_read]
    with q hq hq' hg
  have hr := NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small)
  have h₁ := expansion A h hs hb hw ha hP (region_measurable hD) w q hq'.2.2.2 hg.1.1
  have h₂ := RealArc.bulk_read e s hc v h hs hb ha hw A.stage.bulk_one hr q hq'.2.2.2
    hg.1.1 (region_measurable hD) A.stage.bulk z Q Y₀ hQ
  refine ⟨_,h₁,?_⟩
  dsimp only at h₂
  rw [region_integral hD hX _ _ _ _ _ _ (he _ hq _ _ _),h₀,mul_assoc,mul_left_comm] at h₂
  rw [one_mul]
  exact h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
