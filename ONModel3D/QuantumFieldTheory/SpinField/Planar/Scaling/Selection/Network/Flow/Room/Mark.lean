module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Refine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Identify the first blocked mark in the Borel numbering. The grid count is an explicit bound on the remaining depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Metric MeasureTheory
open Volume (Space center dist_center)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Classical

variable {A B : ℝ} {q s : Sphere} {w : Family} {i j : Item}
    {k : ℕ} {S : Finset Space} {z : Space}
variable {v : Family} {m n : ℕ} {t : Spacing} {x y : Point 2}
variable {κ : Type} {F : Frame κ} {l : Fin w.1} {b : Fin F.ends.count}
variable {a : Fin w.1} {b₀ : Spacing} {r : ℕ} {p : Frame.Place r}

theorem slot_eq (w : Family) (a : Fin w.1) (k : ℕ) :
    slot w (Nat.pair a.val k) = w.2 a := by
  simp [slot,Nat.unpair_pair,a.isLt]

theorem slot_index (h : IsMark w m) :
    ∃ a : Fin w.1, slot w m = w.2 a := by
  unfold IsMark slot at h
  split at h
  · rename_i ha
    exact ⟨⟨_,ha⟩,dite_eq_left ha⟩
  exact False.elim ((lt_irrefl 0) h.1)

theorem mark_at (b : Spacing) (h : IsMark w m) :
    MarkAt b.val (markSphere b w m) (Nat.unpair m).2 (slot w m) := by
  unfold IsMark at h
  unfold markSphere
  generalize slot w m = i at *
  rcases i with u|⟨x,t,n⟩
  · exact False.elim ((lt_irrefl 0) h.1)
  exact ⟨t,n,rfl,h.2,rfl⟩

theorem cut_at (h : Fit F) (hw : Legal F.protect F.ratio.val w.2) (hm : IsMark w m) :
    ∃ a, Cut F.protect F.ratio.val w (markSphere F.ratio w m) (Nat.unpair m).2 a := by
  obtain ⟨a,ha⟩ := slot_index hm
  exact ⟨a,of_fit h,hw,by rw [← ha]; exact mark_at F.ratio hm⟩

theorem not_blocked (hp : p ∉ F.blocked) (a : Fin p.1.1) :
    ClearBand F.protect F.ratio.val p.2.1 (p.1.2 a) := by
  intro k s hm hh
  obtain ⟨t,n,he,hk,hs⟩ := hm
  have h₁ : IsMark p.1 (Nat.pair a.val k) := by
    rw [IsMark,slot_eq,he,Nat.unpair_pair]
    exact ⟨Nat.succ_pos _,hk⟩
  have h₂ : markSphere F.ratio p.1 (Nat.pair a.val k) = s := by
    rw [markSphere,slot_eq,he,Nat.unpair_pair]
    exact Prod.ext rfl (Subtype.ext hs.symm)
  apply hp
  refine ⟨Nat.pair a.val k,h₁,?_⟩
  rw [h₂,Nat.unpair_pair]
  exact hh

theorem blocked_at (hp : p ∈ F.blocked) :
    IsMark p.1 (firstMark F.protect F.ratio (p.1,p.2.1)) ∧
      MeetsBand F.protect F.ratio.val (Nat.unpair (firstMark F.protect F.ratio (p.1,p.2.1))).2
        (F.gate p) p.2.1 :=
  Nat.sInf_mem (s := {m | (p.1,p.2.1) ∈ Blocks F.protect F.ratio m}) hp

theorem fit_at (h : Fit F) (hw : Buffered F.protect F.ratio.val p.2.1 p.1)
    (hp : p ∉ F.blocked) (i : Fin p.1.1) : Spared F.protect F.ratio.val p.2.1 (p.1.2 i) :=
  hw.spared (of_fit h) (not_blocked hp) i

theorem consume_at (h : Fit F) (hw : Buffered F.protect F.ratio.val p.2.1 p.1)
    (hp : p ∈ F.blocked) (hg : Covers S) :
    (trace F.protect F.ratio.val p.2.1 S (F.dropped p).1).card <
      (trace F.protect F.ratio.val p.2.1 S p.1).card := by
  obtain ⟨h₁,h₂⟩ := blocked_at hp
  obtain ⟨a,c⟩ := cut_at h hw.legal h₁
  exact c.consume hg (hw.chains a c.mark.chain) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
