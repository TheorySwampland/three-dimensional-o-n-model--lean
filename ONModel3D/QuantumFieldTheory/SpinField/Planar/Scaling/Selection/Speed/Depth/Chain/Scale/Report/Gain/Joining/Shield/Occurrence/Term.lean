module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occurrence.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Side

/-! Observe the kernel on one specified item. The common punctured samples recover each coefficient separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Occurrence

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (slot_eq markSet mem_markSet pair_mark)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open QFTInfra.Foundation (Point)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {u r K : ℝ}
    {X U : Finset Site} {w z v : Flow.Family} {n k m l : ℕ} {i j : Item}
open Address
open Scaling.Selection.Letter.Period.Magnetic (N)
open Transfer.Shell (Root Operator)
open Filter
open scoped Topology
variable {a η θ : Wide} {t δ c B : ℝ} {s : NNReal} {ℓ : Filter ℝ} [ℓ.NeBot]
    {P : Table.Map (Site × Fiber F u r X)} {Q : Table.Map (Site × Fiber F u r U)}

def term (δ : ℝ) (a : Wide) (P : Table.Map (Site × Fiber F u r X))
    (w : Flow.Family) (i : Item) (m : ℕ) (E : Operator) : ℝ :=
  Slot.price F a.val w * E (Transfer.Shell.test P (Address.report F u δ r X i)) (a,m,w)

theorem reads (a : Wide) (P : Table.Map (Site × Fiber F u r X))
    (hc : 1 ≤ c) (x : Site) :
    Transfer.Reads F u r X false a (Transfer.Shell.test P x) c (net c a P x) := by
  intro v hv
  rw [Transfer.Shell.test_eq P _ hv]
  exact net_pay hc a P (x,⟨v,hv⟩)

variable {J : Root → Flow.Family → Prop} {E : ℝ → Operator}

theorem expansion (e : Transfer.Series J E K s t) (δ : ℝ) (a : Wide)
    (P : Table.Map (Site × Fiber F u r X)) (w : Flow.Family) (i : Item) (m : ℕ)
    (x : ℝ) (hx : ‖x‖ < (s:ℝ)) :
    HasSum (fun n => x^n * term δ a P w i m (e.z n)) (term δ a P w i m (E (t+x))) := by
  let L := (ContinuousLinearMap.apply ℝ ℝ
    (Transfer.Shell.test P (Address.report F u δ r X i))).comp (Transfer.atRow (a,m,w))
  refine (((e.sum x hx).mapL L).mul_left (Slot.price F a.val w)).congr_fun fun n => ?_
  rw [map_smul,smul_eq_mul,mul_left_comm]
  rfl

theorem coefficient (hℓ : ℓ ≤ 𝓝[≠] 0)
    (e : Transfer.Series J E K s t) (hs : 0 < s)
    (h : ∀ᶠ x in ℓ, term δ a Q z i l (E (t+x)) = B * term δ a P w i m (E (t+x)))
    (n : ℕ) : term δ a Q z i l (e.z n) = B * term δ a P w i m (e.z n) := by
  have ht : Tendsto id ℓ (𝓝 (0:ℝ)) := hℓ.trans nhdsWithin_le_nhds
  refine terms_eq (u := fun n => term δ a P w i m (e.z n))
    (v := fun n => term δ a Q z i l (e.z n)) hℓ ?_ n
  filter_upwards [h,ht.norm.eventually (gt_mem_nhds
    (show ‖(0:ℝ)‖ < (s:ℝ) by rw [norm_zero]; exact hs))] with x hx h₀
  exact ⟨_,expansion e δ a P w i m x h₀,hx ▸ expansion e δ a Q z i l x h₀⟩

theorem zero (δ : ℝ) (a : Wide) (P : Table.Map (Site × Fiber F u r X))
    (w : Flow.Family) (i : Item) (m : ℕ) (E : Operator)
    (h : ∀ y, P (Address.report F u δ r X i,y) = 0) :
    term δ a P w i m E = 0 := by
  have he : Transfer.Shell.test P (Address.report F u δ r X i) = 0 := by
    refine Table.ext fun y => ?_
    rw [Transfer.Shell.test,N.pre_apply]
    exact h _
  rw [term,he,map_zero]
  exact mul_zero _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Occurrence
end
