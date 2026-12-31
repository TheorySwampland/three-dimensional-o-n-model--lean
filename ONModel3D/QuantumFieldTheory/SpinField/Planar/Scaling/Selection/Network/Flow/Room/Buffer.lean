module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Access
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Template
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The retained side of an opening still has clear magnetic points, and every remaining chain satisfies the same lower scale bound. -/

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

structure Buffered (A B : ℝ) (q : Sphere) (w : Family) : Prop where
  legal : Legal A B w.2
  points : ∀ i, (w.2 i).marks = 0 → Spared A B q (w.2 i)
  chains : ∀ i, 0 < (w.2 i).marks → thick A q (w.2 i)

theorem Buffered.pass (h : Buffered A B q w) (hl : Legal A B v.2)
    (hv : ∀ i, ∃ j, Fragment A B (v.2 i) (w.2 j)) : Buffered A B q v := by
  refine ⟨hl,fun i hi => ?_,fun i hi => ?_⟩
  · obtain ⟨j,hj⟩ := hv i
    have he := hj.plain hi
    rw [he] at hi ⊢
    exact h.points j hi
  obtain ⟨j,hj⟩ := hv i
  exact hj.thick (h.chains j (hj.chain hi))

theorem Buffered.append (h : Buffered A B q w) (hl : Legal A B (join w v).2)
    (hp : Plain v) (hv : ∀ i, Spared A B q (v.2 i)) : Buffered A B q (join w v) := by
  refine ⟨hl,fun i => ?_,fun i => ?_⟩
  · cases i using Fin.addCases with
    | left i => simpa only [join,Fin.append_left] using h.points i
    | right i =>
      simp only [join,Fin.append_right]
      exact fun _ => hv i
  cases i using Fin.addCases with
  | left i => simpa only [join,Fin.append_left] using h.chains i
  | right i =>
    simp only [join,Fin.append_right,hp i]
    intro he
    exact (Nat.lt_irrefl _ he).elim

theorem Buffered.spared (h : Buffered A B q w) (hr : Ratio A B)
    (hv : ∀ i, ClearBand A B q (w.2 i)) (i : Fin w.1) : Spared A B q (w.2 i) := by
  rcases Nat.eq_zero_or_pos (w.2 i).marks with he|he
  · exact h.points i he
  exact (hv i).spared hr he

theorem Buffered.drop (h : Buffered A B q w) (c : Cut A B w s k l) :
    Buffered A B q (unmark B c.ratio.base s w) := by
  refine h.pass c.unmark_legal fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    obtain ⟨b,_,_,hb,_⟩ := c.left i
    exact ⟨b,by simpa only [unmark,join,Fin.append_left] using hb⟩
  | right i =>
    obtain ⟨b,_,_,hb,_⟩ := c.right i
    exact ⟨b,by simpa only [unmark,join,Fin.append_right] using hb⟩

theorem Buffered.gate (h : Buffered A B q w) (c : Cut A B w s k l)
    (hm : MeetsBand A B k s q) : 8*q.2.val ≤ s.2.val := by
  have ht := h.chains l c.mark.chain
  obtain ⟨hc,hf,_,_⟩ := c.mark.bounds c.ratio
  rw [thick,hc] at ht
  exact meet_large c.ratio.protect s.2.property (ht.trans (max_le_max le_rfl hf)) hm.2

theorem Buffered.close_left (h : Buffered F.protect F.ratio.val q w)
    (c : Cut F.protect F.ratio.val w s k l) (hf : Fit F)
    (hm : MeetsBand F.protect F.ratio.val k s q) (hi : radius (q.1-s.1) < s.2.val)
    (b : Fin F.ends.count) :
    Buffered F.protect F.ratio.val q (join (innerPart F.ratio.val s w)
      ((F.ends.outer b).at F.ends.unit s)) := by
  have hw := h.pass c.inner_legal (fun i => by
    obtain ⟨j,_,_,hj,_⟩ := c.left i
    exact ⟨j,hj⟩)
  refine hw.append (c.cap_left hf b) (Pattern.plain _ _ _) fun i => Or.inl ?_
  let x := ((F.ends.outer b).at F.ends.unit s).2 i
  have ht : 7/4*s.2.val + F.protect*x.last F.ratio.val < radius (x.center-s.1) :=
    (upper_template hf s b i).1
  have hr : 0 < s.2.val := s.2.property
  linarith only [ht,hr,hi,h.gate c hm,triangle x.center q.1 s.1]

theorem Buffered.close_right (h : Buffered F.protect F.ratio.val q w)
    (c : Cut F.protect F.ratio.val w s k l) (hf : Fit F)
    (hm : MeetsBand F.protect F.ratio.val k s q) (hi : s.2.val ≤ radius (q.1-s.1))
    (b : Fin F.ends.count) :
    Buffered F.protect F.ratio.val q (join (outerPart F.ratio.val F.ratio.property s w)
      ((F.ends.inner b).at F.ends.unit s)) := by
  have hw := h.pass c.outer_legal (fun i => by
    obtain ⟨j,_,_,hj,_⟩ := c.right i
    exact ⟨j,hj⟩)
  refine hw.append (c.cap_right hf b) (Pattern.plain _ _ _) fun i => Or.inl ?_
  let x := ((F.ends.inner b).at F.ends.unit s).2 i
  have ht : radius (x.center-s.1) + F.protect*x.last F.ratio.val < 3/4*s.2.val :=
    lower_template hf s b i
  have hr : 0 < s.2.val := s.2.property
  linarith only [ht,hr,hi,h.gate c hm,triangle q.1 x.center s.1,radius_flip q.1 x.center]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
