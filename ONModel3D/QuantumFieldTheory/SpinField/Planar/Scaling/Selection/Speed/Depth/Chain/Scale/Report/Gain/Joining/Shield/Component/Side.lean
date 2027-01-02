module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Report

/-! A single comparison covers both a change of enumeration and a change of carrier with an adjoining fixed diagram. The multiplier for the empty comparison is one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Start
open Network.Flow.Room (slot_eq)
open scoped Classical

variable {κ I Z J Q : Type} {F : Frame κ} {T : Tuning κ}
    {u r B C K : ℝ} {X Y V : Finset Site} {a η θ : Wide}
    {w v : Flow.Family} {m l n : ℕ}

open Transfer (amount localValue)
variable {U : Finset Site} {f g : Table.Map (Site × Fiber F u r V)}
    {x : Site} {z : Flow.Family} {c : ℝ}
variable {P : Table.Map (Site × Fiber F u r X)} {Q : Table.Map (Site × Fiber F u r U)}
    {k δ : ℝ}

def emptyGraph : Flow.Family := ⟨0,Fin.elim0⟩

theorem empty_nodes : nodes emptyGraph = ∅ := by
  change (univ : Finset (Fin 0)).image Fin.elim0 = _
  rw [univ_eq_empty,image_empty]

def Symmetric (a : Wide) (P : Table.Map (Site × Fiber F u r X)) : Prop :=
  ∀ x, Diamond.Natural F u r X (paid a P x)

structure Side (F : Frame κ) (u r : ℝ) (X U : Finset Site) (v : Flow.Family) : Prop where
  part : X ⊆ U
  remote : Remote F u r X v
  legal : Legal F.protect F.ratio.val v.2

structure Match (δ : ℝ) (a : Wide) (v : Flow.Family) (k : ℝ)
    (P : Table.Map (Site × Fiber F u r X)) (Q : Table.Map (Site × Fiber F u r U)) : Prop
    extends Side F u r X U v where
  symmetric : Symmetric a Q
  inside : ∀ x ∈ X, Diamond.Linked F u r X U v k (paid a P x) (paid a Q x)
  leg : ∀ w, Carrier F u r X w → ∀ i ∈ nodes w,
    Diamond.Linked F u r X U v k (paid a P (Address.report F u δ r X i))
      (paid a Q (Address.report F u δ r U i))

theorem Side.same (F : Frame κ) (u r : ℝ) (X : Finset Site) :
    Side F u r X X emptyGraph := by
  refine ⟨Subset.refl _,?_,fun {i} => Fin.elim0 i⟩
  intro x _ i hi
  rw [empty_nodes] at hi
  exact False.elim (notMem_empty _ hi)

theorem Symmetric.same (h : Symmetric a P) (δ : ℝ) : Match δ a emptyGraph 1 P P := by
  have hh (x : Site) : Diamond.Linked F u r X X emptyGraph 1 (paid a P x) (paid a P x) := by
    intro w z hw hz he
    rw [one_mul]
    rw [empty_nodes,union_empty] at he
    exact h x z w hz hw he
  exact ⟨Side.same ..,h,fun x _ => hh x,fun _ _ _ _ => hh _⟩

theorem Symmetric.net (h : Symmetric a P) (hf : Fit F) (c : ℝ) (x : Site) :
    Diamond.Natural F u r X (Component.net c a P x) := by
  intro w z hw hz he
  rw [Component.net,Component.net,h x w z hw hz he,amount_eq hf hw.1 hz.1 he c]

theorem Side.priced (h : Side F u r X U v) (hf : Fit F)
    (hw : Carrier F u r X w) (hz : Carrier F u r U z) (he : nodes z = nodes w ∪ nodes v)
    (c : ℝ) : Transfer.amount c z = Transfer.amount c w * Transfer.amount c v :=
  amount_added hf h.remote h.legal hw hz.1 he c

theorem Side.linked (h : Side F u r X U v) (hf : Fit F) {x y : Site}
    (hl : Diamond.Linked F u r X U v k (paid a P x) (paid a Q y)) (c : ℝ) :
    Diamond.Linked F u r X U v (k / Transfer.amount c v) (net c a P x) (net c a Q y) := by
  intro w z hw hz he
  rw [net,net,hl _ _ hw hz he,h.priced hf hw hz he c,mul_comm (Transfer.amount c w),
    div_mul_div_comm]

theorem Side.restore (h : Side F u r X U v) (hf : Fit F)
    (hw : Carrier F u r X w) (hz : Carrier F u r U z) (he : nodes z = nodes w ∪ nodes v)
    (hc : 1 ≤ c) (k x : ℝ) :
    Transfer.amount c z * (k / Transfer.amount c v * x) = k * (Transfer.amount c w * x) := by
  have hp : Transfer.amount c v ≠ 0 := (pow_pos (one_pos.trans_le hc) _).ne'
  rw [h.priced hf hw hz he c,mul_assoc,← mul_assoc (Transfer.amount c v),
    mul_div_cancel₀ _ hp,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component
end
