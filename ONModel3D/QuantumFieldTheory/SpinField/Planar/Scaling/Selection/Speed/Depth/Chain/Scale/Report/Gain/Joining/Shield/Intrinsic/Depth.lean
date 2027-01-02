module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Order

/-! The true inner capped value also evaluates far diagrams without a prescribed lattice window. Keep the finite trace budget directly on proper diagrams. -/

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

def Symmetric (F : Frame κ) (W : Values) : Prop :=
  ∀ w z, Proper F w → Proper F z → nodes w = nodes z → W w = W z

structure Quota (F : Frame κ) (q : Flow.Sphere) (n : ℕ) (w : Flow.Family) : Prop where
  proper : Proper F w
  power : ∃ p : ℤ, q.2.val = F.period^p
  buffer : Buffered F.protect F.ratio.val q w
  trace : ∃ S, Room.Covers S ∧ (Room.trace F.protect F.ratio.val q S w).card ≤ n

theorem at_depth {K : ℝ} (ht : Ample F T K) (hw : Proper F w)
    (hp : ∃ p : ℤ, q.2.val = F.period^p) (hb : Buffered F.protect F.ratio.val q w) :
    Quota F q T.depth w := by
  obtain ⟨S,hS,he⟩ := ht.margins.grid
  exact ⟨hw,hp,hb,S,hS,(card_filter_le _ _).trans_eq he.symm⟩

namespace Quota

variable (hf : Fit F) (hp : Slot.Placement F (1/3))
include hf

theorem zero (R : Quota F q 0 w) : Room.tag (w,q) ∉ F.blocked := by
  intro hm
  obtain ⟨S,hS,hc⟩ := R.trace
  exact Nat.not_lt_zero _ ((Room.consume_at hf R.buffer hm hS).trans_le hc)

include hp

theorem opens (R : Quota F q n w) {K : ℝ} (ht : Ample F T K) :
    Room.Opens F K n (w,q) := by
  obtain ⟨S,hS,hc⟩ := R.trace
  exact ht.opens hf hp hS R.power R.proper.tuned R.buffer hc

variable (hg : g.item ∈ nodes w)
include hg

theorem inside (R : Quota F q n w) (a : Transfer.Pair F) :
    Proper F (g.inside a w) := by
  obtain ⟨_,hc,_⟩ := Gate.cut hf R.proper.legal hg
  exact hc.proper_left R.proper.tuned hf hp a.1

theorem outside (R : Quota F q n w) (a : Transfer.Pair F) :
    Proper F (g.outside a w) := by
  obtain ⟨_,hc,_⟩ := Gate.cut hf R.proper.legal hg
  exact hc.proper_right R.proper.tuned hf hp a.2

theorem shelf (R : Quota F q n w) (a : Transfer.Pair F) : Proper F (g.shelf a w) := by
  rw [Gate.shelf]
  split
  · exact R.outside hf hp hg a
  exact R.inside hf hp hg a

theorem branch (R : Quota F q n w) (b : Branch F) :
    Proper F (g.follow b w) ∧ Buffered F.protect F.ratio.val q (g.follow b w) := by
  obtain ⟨_,hc,_⟩ := Gate.cut hf R.proper.legal hg
  cases b with
  | none => exact ⟨hc.proper_drop R.proper.tuned,R.buffer.drop hc⟩
  | some a =>
    rw [Gate.follow]
    split
    · rename_i he
      exact ⟨R.inside hf hp hg a,R.buffer.close_left hc hf g.meets he _⟩
    rename_i he
    exact ⟨R.outside hf hp hg a,R.buffer.close_right hc hf g.meets (le_of_not_gt he) _⟩

theorem follow (R : Quota F q (n+1) w) (b : Branch F) : Quota F q n (g.follow b w) := by
  obtain ⟨hc,hb⟩ := R.branch hf hp hg b
  obtain ⟨a,he,_⟩ := Gate.cut hf R.proper.legal hg
  obtain ⟨S,hS,ht⟩ := R.trace
  have hu := he.consume hS (R.buffer.chains a he.mark.chain) g.meets
  exact ⟨hc,R.power,hb,S,hS,(card_le_card (g.trace_le w b S)).trans
    (Nat.le_of_lt_succ (hu.trans_le ht))⟩

end Quota

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end
