module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Branch

/-! Two openings keep the same diagram in either order. Each scalar factor also sees the same complementary diagram. -/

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

namespace Adjacent

variable (p : Adjacent g h)
include p

theorem keeps_added {b : Branch F} (hx : g.adds b x) : h.keeps x := by
  cases b with
  | none =>
    rcases hx with hu|hu
    · exact p.fragment (Gate.lower_fragment p.fit hu)
    exact p.fragment (Gate.upper_fragment p.fit hu)
  | some a =>
    rw [Gate.adds] at hx
    split at hx
    · rename_i he
      rcases hx with hu|hu
      · exact p.fragment (Gate.lower_fragment p.fit hu)
      exact p.upper he _ hu
    rename_i he
    rcases hx with hu|hu
    · exact p.fragment (Gate.upper_fragment p.fit hu)
    exact p.lower he _ hu

variable (hw : Legal F.protect F.ratio.val w.2)
    (hg : g.item ∈ nodes w) (hh : h.item ∈ nodes w)
include hw hg hh

theorem survives (b : Branch F) : h.item ∈ nodes (g.follow b w) :=
  (Gate.follow_mem p.fit hw hg b).mpr (.inl ⟨hh,Gate.accepts_of_keeps p.swap.keeps b⟩)

theorem shelf (b : Branch F) (hb : Legal F.protect F.ratio.val (g.follow b w).2)
    (a : Transfer.Pair F) : nodes (h.shelf a (g.follow b w)) = nodes (h.shelf a w) := by
  ext x
  rw [Gate.shelf_mem p.fit hb (p.survives hw hg hh b) a,Gate.shelf_mem p.fit hw hh a,
    Gate.follow_mem p.fit hw hg b]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨(⟨hx,_⟩|hx),he⟩
    · exact ⟨hx,he⟩
    exact False.elim (Gate.aside_excludes he (p.keeps_added hx))
  rintro ⟨hx,he⟩
  have hu := p.swap.aside (legal_free hw hx hh he.1) he
  exact ⟨.inl ⟨hx,Gate.accepts_of_keeps hu b⟩,he⟩

theorem twice (b c : Branch F) (hb : Legal F.protect F.ratio.val (g.follow b w).2) :
    x ∈ nodes (h.follow c (g.follow b w)) ↔
      (x ∈ nodes w ∧ g.accepts b x ∧ h.accepts c x) ∨ g.adds b x ∨ h.adds c x := by
  rw [Gate.follow_mem p.fit hb (p.survives hw hg hh b) c,Gate.follow_mem p.fit hw hg b]
  constructor
  · rintro (⟨(⟨hx,hb'⟩|he),hc⟩|he)
    · exact .inl ⟨hx,hb',hc⟩
    · exact .inr (.inl he)
    exact .inr (.inr he)
  rintro (⟨hx,hb',hc⟩|he|he)
  · exact .inl ⟨.inl ⟨hx,hb'⟩,hc⟩
  · exact .inl ⟨.inr he,Gate.accepts_of_keeps (p.keeps_added he) c⟩
  exact .inr he

theorem exchange (b c : Branch F) (hb : Legal F.protect F.ratio.val (g.follow b w).2)
    (hc : Legal F.protect F.ratio.val (h.follow c w).2) :
    nodes (h.follow c (g.follow b w)) = nodes (g.follow b (h.follow c w)) := by
  ext x
  rw [p.twice hw hg hh b c hb,p.swap.twice hw hh hg c b hc]
  exact or_congr (and_congr Iff.rfl and_comm) or_comm

end Adjacent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond
end
