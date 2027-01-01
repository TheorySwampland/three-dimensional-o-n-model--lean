module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Ready

/-! At a chosen obstruction the retained test changes to the scalar reading only when the new center passes to the inside. -/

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

def Natural (F : Frame κ) (u r : ℝ) (X : Finset Site) (V : Values) : Prop :=
  ∀ w v, Carrier F u r X w → Carrier F u r X v → nodes w = nodes v → V w = V v

namespace Gate

def test (g : Gate F q) (W V : Values) : Branch F → Values
  | none => V
  | some _ => if g.enters then W else V

def fee (g : Gate F q) (W V : Values) (D : Transfer.Dual F) (w : Flow.Family) :
    Branch F → ℝ
  | none => 1
  | some a => -D a * (if g.enters then V else W) (g.shelf a w)

def expand (g : Gate F q) (W V : Values) (d : Transfer.Vector F)
    (D : Transfer.Dual F) (n : ℕ) (w : Flow.Family) :=
  ∑ b : Branch F, g.fee W V D w b * openValue F W d D n (g.test W V b) (g.follow b w) q

theorem raw (hg : g.item ∈ nodes w) (he : g.ball = F.gate (tag (w,q)))
    (W V : Values) (d : Transfer.Vector F) (D : Transfer.Dual F) (n : ℕ) :
    openValue F W d D (n+1) V w q = g.expand W V d D n w := by
  have hi : g.enters ↔ tag (w,q) ∈ F.interior := by rw [enters,he]; rfl
  rw [openValue,ite_eq_left (Gate.blocked hg),expand,Fintype.sum_option,
    fee,one_mul,test,follow,he,sub_eq_add_neg,← sum_neg_distrib]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun a _ => ?_)
  by_cases hh : g.enters
  · rw [ite_eq_left (hi.mp hh),fee,test,follow,shelf,ite_eq_left hh,ite_eq_left hh,
      ite_eq_left hh,ite_eq_left hh,inside,outside,he,neg_mul,neg_mul,mul_assoc,mul_comm
        (V _)]
    rfl
  rw [ite_eq_right (mt hi.mpr hh),fee,test,follow,shelf,ite_eq_right hh,ite_eq_right hh,
    ite_eq_right hh,ite_eq_right hh,inside,outside,he,neg_mul,neg_mul,mul_assoc]
  rfl

theorem test_natural (hW : Natural F u r X W) (hV : Natural F u r X V)
    (g : Gate F q) (b : Branch F) : Natural F u r X (g.test W V b) := by
  cases b with
  | none => exact hV
  | some a => rw [test]; split <;> assumption

variable (hs : Contact.Setup F T u) (R : Ready F u r X q n w) (S : Ready F u r X q n v)
    (hg : g.item ∈ nodes w) (hh : g.item ∈ nodes v) (he : nodes w = nodes v)
include hs R S hg hh he

theorem follow_eq (b : Branch F) : nodes (g.follow b w) = nodes (g.follow b v) := by
  ext x
  rw [follow_mem hs.fit R.buffer.legal hg,follow_mem hs.fit S.buffer.legal hh,he]

theorem shelf_eq (a : Transfer.Pair F) : nodes (g.shelf a w) = nodes (g.shelf a v) := by
  ext x
  rw [shelf_mem hs.fit R.buffer.legal hg,shelf_mem hs.fit S.buffer.legal hh,he]

theorem fee_eq (hW : Natural F u r X W) (hV : Natural F u r X V)
    (D : Transfer.Dual F) (b : Branch F) : g.fee W V D w b = g.fee W V D v b := by
  cases b with
  | none => rfl
  | some a =>
    have hp : Natural F u r X (if g.enters then V else W) := by split <;> assumption
    exact congrArg (-D a * ·) (hp _ _ (R.shelf hs hg a) (S.shelf hs hh a)
      (shelf_eq hs R S hg hh he a))

end Gate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond
end
