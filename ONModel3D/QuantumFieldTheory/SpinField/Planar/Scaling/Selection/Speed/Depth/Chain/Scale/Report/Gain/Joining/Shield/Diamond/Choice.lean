module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Shape

/-! The least blocked number always selects the least obstructing level of the chosen item. The latter condition is intrinsic to the item. -/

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

structure Gate (F : Frame κ) (q : Flow.Sphere) where
  item : Item
  ball : Flow.Sphere
  level : ℕ
  mark : MarkAt F.ratio.val ball level item
  meets : MeetsBand F.protect F.ratio.val level ball q
  least : ∀ (t : Flow.Sphere) (l : ℕ), MarkAt F.ratio.val t l item →
    MeetsBand F.protect F.ratio.val l t q → level ≤ l

theorem mark_unique (hs : MarkAt B s k i) (ht : MarkAt B t k i) : s = t := by
  obtain ⟨a,n,rfl,_,ha⟩ := hs
  obtain ⟨b,m,h,_,hb⟩ := ht
  obtain ⟨hc,h'⟩ := Prod.mk.inj (Sum.inr.inj h)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
  exact Prod.ext hc (Subtype.ext (ha.trans hb.symm))

variable {g h : Gate F q}

theorem Gate.eq (he : g.item = h.item) : g = h := by
  have hl := g.least h.ball h.level (he.symm ▸ h.mark) h.meets
  have hr := h.least g.ball g.level (he ▸ g.mark) g.meets
  have hn := le_antisymm hl hr
  have hb := mark_unique g.mark (he.symm ▸ hn.symm ▸ h.mark)
  cases g
  cases h
  dsimp only at he hn hb
  subst_vars
  rfl

theorem blocks {i₀ : Fin w.1} (h : MarkAt F.ratio.val t l (w.2 i₀))
    (ht : MeetsBand F.protect F.ratio.val l t q) :
    (w,q) ∈ Blocks F.protect F.ratio (Nat.pair i₀.val l) := by
  obtain ⟨a,m,he,hn,hs⟩ := h
  have hb : IsMark w (Nat.pair i₀.val l) := by
    rw [IsMark,slot_eq,he,Nat.unpair_pair]
    exact ⟨Nat.succ_pos _,hn⟩
  have hg : markSphere F.ratio w (Nat.pair i₀.val l) = t := by
    rw [markSphere,slot_eq,he,Nat.unpair_pair]
    exact Prod.ext rfl (Subtype.ext hs.symm)
  exact ⟨hb,by rw [hg,Nat.unpair_pair]; exact ht⟩

theorem Gate.blocked (hg : g.item ∈ nodes w) : tag (w,q) ∈ F.blocked := by
  obtain ⟨a,ha⟩ := mem_nodes.mp hg
  exact ⟨_,blocks (i₀ := a) (ha.symm ▸ g.mark) g.meets⟩

theorem selected (hp : tag (w,q) ∈ F.blocked) :
    ∃ g : Gate F q, g.item ∈ nodes w ∧ g.ball = F.gate (tag (w,q)) := by
  let m := firstMark F.protect F.ratio (w,q)
  obtain ⟨hm,ht⟩ := blocked_at hp
  change IsMark w m at hm
  have hu : (Nat.unpair m).1 < w.1 := by
    by_contra hn
    have hx := hm.1
    rw [slot,dite_eq_right hn] at hx
    exact lt_irrefl 0 hx
  let a : Fin w.1 := ⟨_,hu⟩
  have he : w.2 a = slot w m := by rw [slot,dite_eq_left hu]
  have hmin (t : Flow.Sphere) (l : ℕ)
      (hz : MarkAt F.ratio.val t l (w.2 a))
      (hy : MeetsBand F.protect F.ratio.val l t q) : (Nat.unpair m).2 ≤ l := by
    have hm' : m ≤ Nat.pair a.val l :=
      Nat.sInf_le (s := {k | (w,q) ∈ Blocks F.protect F.ratio k}) (blocks hz hy)
    by_contra! hh
    exact (Nat.pair_lt_pair_right (Nat.unpair m).1 hh).not_ge (by rwa [Nat.pair_unpair])
  exact ⟨⟨w.2 a,_,_,he.symm ▸ mark_at F.ratio hm,ht,hmin⟩,mem_nodes.mpr ⟨a,rfl⟩,rfl⟩

theorem Gate.cut (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (hg : g.item ∈ nodes w) :
    ∃ a, Cut F.protect F.ratio.val w g.ball g.level a ∧ w.2 a = g.item := by
  obtain ⟨a,ha⟩ := mem_nodes.mp hg
  exact ⟨a,⟨of_fit hf,hw,ha.symm ▸ g.mark⟩,ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond
end
