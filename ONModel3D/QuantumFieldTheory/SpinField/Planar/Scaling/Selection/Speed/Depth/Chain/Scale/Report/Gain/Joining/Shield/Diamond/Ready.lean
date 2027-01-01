module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Input

/-! The grid trace bounds every opening order. Every permitted branch preserves the carrier and reduces the available depth. -/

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

structure Ready (F : Frame κ) (u r : ℝ) (X : Finset Site) (q : Flow.Sphere)
    (n : ℕ) (w : Flow.Family) : Prop where
  registered : Passage.Registered F u r X w q
  power : ∃ p : ℤ, q.2.val = F.period^p
  buffer : Buffered F.protect F.ratio.val q w
  depth : ∃ S, Covers S ∧ (Room.trace F.protect F.ratio.val q S w).card ≤ n

theorem ready (hs : Contact.Setup F T u) (hw : Passage.SiteOpen F K u r X T.depth w q)
    (hq : ∃ p : ℤ, q.2.val = F.period^p) : Ready F u r X q T.depth w := by
  obtain ⟨_,h⟩ := hs.ample
  obtain ⟨S,hS,he⟩ := h.margins.grid
  exact ⟨hw.registered,hq,hw.buffer,S,hS,(card_filter_le _ _).trans_eq he.symm⟩

theorem Gate.trace_le (g : Gate F q) (w : Flow.Family) (b : Branch F) (S : Finset Volume.Space) :
    Room.trace F.protect F.ratio.val q S (g.follow b w) ⊆
      Room.trace F.protect F.ratio.val q S
        (unmark F.ratio.val F.ratio.property g.ball w) := by
  cases b with
  | none => exact Subset.rfl
  | some a =>
    rw [Gate.follow]
    split <;>
      simp only [Gate.inside,Gate.outside,unmark,trace_join,
        trace_plain _ _ _ _ (Pattern.plain _ _ _),union_empty]
    · exact subset_union_left
    exact subset_union_right

namespace Ready

variable (hs : Contact.Setup F T u) (R : Ready F u r X q n w)
include hs

theorem zero (R : Ready F u r X q 0 w) : tag (w,q) ∉ F.blocked := by
  intro hm
  obtain ⟨S,hS,hc⟩ := R.depth
  exact Nat.not_lt_zero _ ((consume_at hs.fit R.buffer hm hS).trans_le hc)

include R

theorem shoots (h : tag (w,q) ∉ F.blocked) (i : Fin F.ends.count) (m : ℕ) :
    Carrier F u r X (Flow.join w (Transfer.shoot F i q m)) := by
  obtain ⟨_,hA⟩ := hs.ample
  have ht := hA.terminal hs.fit hs.templates
    (show ClearAt F w q from ⟨R.buffer.legal,R.registered.1.2.1,R.power,fit_at hs.fit R.buffer h⟩)
  exact Transfer.shoot_carrier (p := (⟨0,le_rfl,zero_le_one⟩,w,q)) hs R.registered ht i m

variable (hg : g.item ∈ nodes w)
include hg

theorem inside (a : Transfer.Pair F) : Carrier F u r X (g.inside a w) := by
  obtain ⟨_,hc,_⟩ := Gate.cut hs.fit R.buffer.legal hg
  obtain ⟨x,hx,hk⟩ := Passage.kept hc R.registered.1
  exact (Passage.inner hc hs.fit hs.templates R.registered.1 hk a.1).enlarge
    le_rfl (singleton_subset_iff.mpr hx)

theorem outside (a : Transfer.Pair F) : Carrier F u r X (g.outside a w) := by
  obtain ⟨_,hc,_⟩ := Gate.cut hs.fit R.buffer.legal hg
  exact (R.registered.outer hs.fit hs.templates hc a.2).1

theorem shelf (a : Transfer.Pair F) : Carrier F u r X (g.shelf a w) := by
  rw [Gate.shelf]
  split
  · exact R.outside hs hg a
  exact R.inside hs hg a

theorem branch (b : Branch F) : Carrier F u r X (g.follow b w) ∧
    Buffered F.protect F.ratio.val q (g.follow b w) := by
  obtain ⟨_,hc,_⟩ := Gate.cut hs.fit R.buffer.legal hg
  cases b with
  | none => exact ⟨Passage.drop hc hs.fit R.registered.1,R.buffer.drop hc⟩
  | some a =>
    rw [Gate.follow]
    split
    · rename_i he
      exact ⟨R.inside hs hg a,R.buffer.close_left hc hs.fit g.meets he _⟩
    rename_i he
    exact ⟨R.outside hs hg a,R.buffer.close_right hc hs.fit g.meets (le_of_not_gt he) _⟩

omit R in
theorem follow (R : Ready F u r X q (n+1) w) (b : Branch F) :
    Ready F u r X q n (g.follow b w) := by
  obtain ⟨hc,hb⟩ := R.branch hs hg b
  obtain ⟨a,he,_⟩ := Gate.cut hs.fit R.buffer.legal hg
  obtain ⟨S,hS,ht⟩ := R.depth
  have hu := he.consume hS (R.buffer.chains a he.mark.chain) g.meets
  exact ⟨⟨hc,R.registered.2⟩,R.power,hb,S,hS,(card_le_card (g.trace_le w b S)).trans
    (Nat.le_of_lt_succ (hu.trans_le ht))⟩

end Ready

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond
end
