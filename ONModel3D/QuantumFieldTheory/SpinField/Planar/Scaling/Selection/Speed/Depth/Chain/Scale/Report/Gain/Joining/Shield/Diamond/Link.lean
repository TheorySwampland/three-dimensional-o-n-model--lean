module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Order
import Mathlib.Tactic.Ring

/-! The fixed exterior contributes exactly its single multiplier to every term, including a term in which the active opening changes to the scalar test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond

open Network Network.Flow Network.Flow.Room Finset
open QFTInfra.Foundation (radius)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open scoped Classical

variable {κ : Type} {F : Frame κ} {X : Finset Site} {u r A B : ℝ}
    {q s t : Flow.Sphere} {i j x : Item} {k l m n : ℕ}
    {w v : Flow.Family}
variable {g h : Gate F q}
variable {T : Tuning κ} {K : ℝ}
open Transfer (Values openValue)
variable {W V : Values} {d : Transfer.Vector F} {D : Transfer.Dual F}
variable {U : Finset Site} {z : Flow.Family} {P : Values} {c : ℝ}

def Linked (F : Frame κ) (u r : ℝ) (X U : Finset Site) (v : Flow.Family)
    (c : ℝ) (V P : Values) : Prop :=
  ∀ w z, Carrier F u r X w → Carrier F u r U z → nodes z = nodes w ∪ nodes v →
    P z = c * V w

theorem Ready.enlarge (R : Ready F u r X q n w) (h : X ⊆ U) : Ready F u r U q n w := by
  obtain ⟨x,hx,he⟩ := R.registered.2
  exact ⟨⟨R.registered.1.enlarge le_rfl h,x,h hx,he⟩,R.power,R.buffer,R.depth⟩

theorem Linked.plain (L : Linked F u r X U v c V P) (hs : Contact.Setup F T u)
    (d : Transfer.Vector F) (D : Transfer.Dual F) (W : Values)
    (R : Ready F u r X q n w) (S : Ready F u r U q n z)
    (he : nodes z = nodes w ∪ nodes v)
    (hw : tag (w,q) ∉ F.blocked) (hz : tag (z,q) ∉ F.blocked) :
    openValue F W d D n P z q = c * openValue F W d D n V w q := by
  rw [Transfer.open_clear _ _ _ _ _ hw,Transfer.open_clear _ _ _ _ _ hz,Transfer.plain,
    Transfer.plain,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [mul_left_comm c]
  refine congrArg (((1/2:ℝ)^n) * ·) ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Transfer.connected,Transfer.connected,L _ _ (R.shoots hs hw i n) (S.shoots hs hz i n)
      (by rw [nodes_join,nodes_join,he,union_right_comm]),
    L _ _ R.registered.1 S.registered.1 he]
  ring

set_option maxHeartbeats 550000 in
theorem Linked.opened (L : Linked F u r X U v c V P) (hs : Contact.Setup F T u)
    (hv : Remote F u r X v) (h : X ⊆ U)
    (hW : Natural F u r U W) (hP : Natural F u r U P)
    (d : Transfer.Vector F) (D : Transfer.Dual F)
    (R : Ready F u r X q n w) (S : Ready F u r U q n z)
    (he : nodes z = nodes w ∪ nodes v) :
    openValue F W d D n P z q = c * openValue F W d D n V w q := by
  induction n generalizing w z with
  | zero => exact L.plain hs d D W R S he (R.zero hs) (S.zero hs)
  | succ n ih =>
    by_cases hw : tag (w,q) ∈ F.blocked
    · obtain ⟨g,hg,hg'⟩ := selected hw
      have hz : g.item ∈ nodes z := he.symm ▸ mem_union_left _ hg
      obtain ⟨h₁,h₂⟩ := order hs hW d D q n
      rw [h₂ P hP _ S g hz,Gate.raw hg hg' W V d D n,Gate.expand,Gate.expand,mul_sum]
      refine sum_congr rfl fun b _ => ?_
      have R' := R.follow hs hg b
      have S' := S.follow hs hz b
      cases b with
      | none =>
        have E := drop_added hs.fit hv R.registered.1 S.buffer.legal he hg
        rw [Gate.fee,Gate.fee,Gate.test,Gate.test,one_mul,one_mul,ih R' S' E]
      | some a =>
        have E := inside_same hs.fit hv R.registered.1 S.buffer.legal he hg a
        have H := outside_added hs.fit hv R.registered.1 S.buffer.legal he hg a
        by_cases hi : g.enters
        · have E' : nodes (g.follow (some a) w) = nodes (g.follow (some a) z) := by
            rw [Gate.follow,Gate.follow,ite_eq_left hi,ite_eq_left hi,E]
          have hf := L _ _ (R.outside hs hg a) (S.outside hs hz a) H
          simp only [Gate.fee,Gate.test,Gate.shelf,ite_eq_left hi,hf,
            h₁ W hW _ _ S' (R'.enlarge h) E'.symm]
          ring
        have H' : nodes (g.follow (some a) z) = nodes (g.follow (some a) w) ∪ nodes v := by
          rw [Gate.follow,Gate.follow,ite_eq_right hi,ite_eq_right hi,H]
        have hf := hW _ _ (S.inside hs hz a) ((R.inside hs hg a).enlarge le_rfl h) E
        simp only [Gate.fee,Gate.test,Gate.shelf,ite_eq_right hi,hf,ih R' S' H']
        ring
    exact L.plain hs d D W R S he hw (clear_added hs.fit hv R.registered.2 he hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond
end
