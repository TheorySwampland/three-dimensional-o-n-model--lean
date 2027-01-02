module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Contribution.Row

/-! Sum the true discounted contact series with the drift, shell and seam coefficients in a common order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Contribution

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
variable {i : Item} {w z : Flow.Family} {m l n : ℕ}
open Occurrence (position number)
open Address (report)
open Transfer.RealArc

variable {j : ℕ}

theorem chain_sum (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X))
    (δ : ℝ) (a : Wide) (j : ℕ) :
    HasSum (fun n => ∑ i ∈ points w.val, chain A δ a j P w.val n i)
      (Component.value (Address.contact δ A.stage.contact hs hc hw r X) a j P w) := by
  simp only [Component.value,Address.contact_run,map_sum,_root_.sum_apply,mul_sum]
  refine (hasSum_sum (s := univ) fun b _ =>
    Address.charge_sum δ hs ((A.stage.contact.series b).bound j) hc a b.1 b.2 w P).congr_fun
      fun n => ?_
  exact sum_comm

include h hs

theorem static_sum (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X))
    (δ : ℝ) (ha : a₀.val ≤ a.val) (j : ℕ) :
    (∑ i ∈ nodes w.val, static A δ a j P w.val i) =
    Component.value (Address.drift δ G u r X A.stage.drift hw A.stage.drift_one) a j P w +
    Component.value (Address.shell δ A.stage.shell
      (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.shell_small))
      (RealArc.shell_law e s hK hc v h hs) hw A.stage.shell_one X) a j P w +
    Component.value (Address.seamRow A hw δ X) a j P w := by
  rw [Address.seamRow,Occurrence.seams _ _ _ _ _ hs.fit δ ha,Occurrence.shells _ _ _ _ _ hs.fit δ ha]
  have hd := Address.drift_value δ A.stage.drift hw A.stage.drift_one hs.fit a j w P
  simp only [static,sum_add_distrib,← sum_filter]
  simp only [point,sum_add_distrib,Component.value,hd,points]

theorem series (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X))
    (δ : ℝ) (ha : a₀.val ≤ a.val) (j : ℕ) :
    HasSum (fun n => ∑ i ∈ nodes w.val, row A δ a j P w.val n i) (old A h hs hw δ a j P w) := by
  have h₁ := chain_sum A hs hw w P δ a j
  have h₂ := hasSum_ite_eq (0:ℕ) (∑ i ∈ nodes w.val, static A δ a j P w.val i)
  have h₃ := h₁.add h₂
  rw [static_sum A h hs hw w P δ ha j,← add_assoc,← add_assoc] at h₃
  rw [old,Address.legs,Component.value_add,Component.value_add]
  refine h₃.congr_fun fun n => ?_
  simp only [row,sum_add_distrib,points,sum_filter]
  by_cases hn : n = 0
  · simp only [hn,ite_true,static_sum A h hs hw w P δ ha j]
  simp only [hn,ite_false,sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Contribution
end
