module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Local

/-! Remove only the mark multiplier used by the scalar recursion. The slot price of the exterior reappears when the multiplier is restored. -/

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

open Transfer (localValue)
variable {U : Finset Site} {f g : Table.Map (Site × Fiber F u r V)}
    {x : Site} {z : Flow.Family} {c : ℝ}

theorem count_nodes (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2) :
    Flow.count w.2 = ∑ x ∈ nodes w, x.marks := by
  rw [nodes,sum_image (Network.Flow.Mark.Tree.injective hf.one F.ratio_ge hw).injOn]
  rfl

theorem amount_eq (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (hv : Legal F.protect F.ratio.val v.2) (he : nodes w = nodes v) (c : ℝ) :
    Transfer.amount c w = Transfer.amount c v := by
  rw [Transfer.amount,Transfer.amount,count_nodes hf hw,count_nodes hf hv,he]

theorem amount_added (hf : Fit F) (hv : Remote F u r X v)
    (hv' : Legal F.protect F.ratio.val v.2)
    (hw : Carrier F u r X w) (hz : Legal F.protect F.ratio.val z.2)
    (he : nodes z = nodes w ∪ nodes v) (c : ℝ) :
    Transfer.amount c z = Transfer.amount c w * Transfer.amount c v := by
  rw [Transfer.amount,Transfer.amount,Transfer.amount,count_nodes hf hw.1,count_nodes hf hv',count_nodes hf hz,
    he,sum_union (hv.disjoint hf hw),pow_add]

def net (c : ℝ) (a : Wide) (f : Table.Map (Site × Fiber F u r V)) (x : Site) :=
  fun w => paid a f x w / Transfer.amount c w

theorem net_pay (hc : 1 ≤ c) (a : Wide) (f : Table.Map (Site × Fiber F u r V))
    (t : Site × Fiber F u r V) :
    Slot.price F a.val t.2.val * f t = Transfer.amount c t.2.val * net c a f t.1 t.2.val := by
  rw [pay,net,Transfer.amount,mul_div_cancel₀ _ (pow_pos (one_pos.trans_le hc) _).ne']

theorem Respects.right (h : Respects X a f g) : Respects X a g g := by
  intro x hx w v hw hv he
  exact (h x hx _ _ hw hw rfl).symm.trans (h x hx _ _ hw hv he)

theorem Respects.left (h : Respects X a f g) : Respects X a f f := by
  intro x hx w v hw hv he
  exact (h x hx _ _ hw hv he).trans (h x hx _ _ hv hv rfl).symm

theorem Respects.net_eq (h : Respects X a f g) (hf : Fit F) (hx : x ∈ V) (c : ℝ)
    (hw : Carrier F u r X w) (hv : Carrier F u r X v) (he : nodes w = nodes v) :
    net c a f x w = net c a g x v := by
  rw [net,net,h x hx w v hw hv he,amount_eq hf hw.1 hv.1 he c]

theorem Respects.natural (h : Respects X a f f) (hf : Fit F) (hx : x ∈ V) (c : ℝ) :
    Diamond.Natural F u r X (net c a f x) :=
  fun _ _ hw hv he => h.net_eq hf hx c hw hv he

theorem Extends.linked (h : Extends X Y U a v f g) (hf : Fit F)
    (hv : Remote F u r X v) (hv' : Legal F.protect F.ratio.val v.2)
    (hx : x ∈ V) (hy : x ∉ Y) (c : ℝ) :
    Diamond.Linked F u r X U v (Slot.price F a.val v / Transfer.amount c v) (net c a f x) (net c a g x) := by
  intro w z hw hz he
  rw [net,net,h x hx hy _ _ hw hz he,amount_added hf hv hv' hw hz.1 he c,
    mul_comm (Transfer.amount c w),div_mul_div_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component
end
