module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Form

/-! The geometric split of the actual paid density agrees with the order-independent expansion at every admissible depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Proper Buffered Ample)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Diamond (Gate Branch Adjacent)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {w z : Flow.Family} {i j : Item} {n m : ℕ} {g h : Gate F q}
    {W : Values}
open Network.Flow.Joint.Density (integrand integrand_form unblocked blocked_form)
open Room (tag Terminal)
variable {d : ℕ} {o : F.Tables}
    (S : F.Quantity o (Fin F.ends.count × Fin d)) (hS : S.weight = Weight.one)
    (K : F.Quantity o (Transfer.Pair F)) (hK : K.weight = Weight.one)
    (p : Fin d)

set_option maxHeartbeats 850000

variable (hf : Fit F) (hp : Slot.Placement F (1/3)) (ht : Ample F T F.bound)
private theorem neg_flip (a b c : ℝ) : -(a*b*c) = -c*b*a := by
  rw [neg_mul,neg_mul,mul_comm (a*b),mul_comm a b,mul_assoc c b a]

include hf hp ht

theorem split (R : Quota F q (n+1) w) (hg : g.item ∈ nodes w)
    (he : g.ball = F.gate (tag (w,q))) :
    entries S hS K hK p W q (n+1) w =
      expanded W (K.form W) (entries S hS K hK p W q) g n w := by
  have hb := Gate.blocked hg
  have ho := R.opens hf hp ht
  rw [Room.Opens,ite_eq_left hb] at ho
  have hi : g.enters ↔ tag (w,q) ∈ F.interior := by rw [Gate.enters,he]; rfl
  rw [entries,expanded,Fintype.sum_option,Gate.fee,one_mul,Gate.follow,he]
  by_cases hh : g.enters
  · rw [blocked_form (E₀ := F.insert S hS) (k := true) K hK W p n rfl hb ho (hi.mp hh),
      sub_eq_add_neg,← sum_neg_distrib]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun a _ => ?_)
    rw [Gate.fee,Gate.shelf,Gate.follow,ite_self,ite_eq_left hh,ite_eq_left hh,
      Gate.inside,Gate.outside,he]
    exact neg_flip _ _ _
  rw [blocked_form (E₀ := F.insert S hS) (k := false) K hK W p n rfl hb ho (mt hi.mpr hh),
    sub_eq_add_neg,← sum_neg_distrib]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun a _ => ?_)
  rw [Gate.fee,Gate.shelf,Gate.follow,ite_self,ite_eq_right hh,ite_eq_right hh,
    Gate.inside,Gate.outside,he]
  exact neg_flip _ _ _

theorem scheme (hW : Symmetric F W) (q : Flow.Sphere) :
    Scheme F q W (K.form W) (entries S hS K hK p W q) :=
  ⟨hf,hp,hW,fun _ _ _ => clear S hS K hK p hf hp ht hW,
    fun _ _ R _ => split S hS K hK p hf hp ht R⟩

theorem opened (hW : Symmetric F W) (R : Quota F q n w) (R' : Quota F q n z)
    (he : nodes w = nodes z) :
    (F.opened (F.insert S hS) K hK n).form W (w,q,p) =
      (F.opened (F.insert S hS) K hK n).form W (z,q,p) :=
  ((scheme S hS K hK p hf hp ht hW q).order n).1 _ _ R R' he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end
