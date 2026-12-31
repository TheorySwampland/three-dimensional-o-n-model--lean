module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Surround
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Cut
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A split removes a grid point in the active band. All surviving marked pieces occupy subsets of their previous protected regions. -/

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

open Finset

def trace (A B : ℝ) (q : Sphere) (S : Finset Space) (w : Family) : Finset Space :=
  S.filter fun v => ∃ i, 0 < (w.2 i).marks ∧ holds A B (w.2 i) (sample q v)

theorem mem_trace : z ∈ trace A B q S w ↔
    z ∈ S ∧ ∃ i, 0 < (w.2 i).marks ∧ holds A B (w.2 i) (sample q z) :=
  mem_filter

theorem trace_join (A B : ℝ) (q : Sphere) (S : Finset Space) (w v : Family) :
    trace A B q S (join w v) = trace A B q S w ∪ trace A B q S v := by
  ext p
  rw [mem_union,mem_trace,mem_trace,mem_trace]
  constructor
  · rintro ⟨h,i,hi⟩
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨h,i,by simpa only [join,Fin.append_left] using hi⟩
    | right i => exact Or.inr ⟨h,i,by simpa only [join,Fin.append_right] using hi⟩
  rintro (⟨h,i,hi⟩|⟨h,i,hi⟩)
  · exact ⟨h,Fin.castAdd _ i,by simpa only [join,Fin.append_left] using hi⟩
  exact ⟨h,Fin.natAdd _ i,by simpa only [join,Fin.append_right] using hi⟩

theorem trace_plain (A B : ℝ) (q : Sphere) (S : Finset Space) (h : Plain w) :
    trace A B q S w = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z hz
  obtain ⟨_,i,hi,_⟩ := mem_trace.mp hz
  exact hi.ne' (h i)

namespace Cut

variable {a : Fin w.1} (h : Cut A B w s k a)

include h

theorem subtrace : trace A B q S (unmark B h.ratio.base s w) ⊆ trace A B q S w := by
  rw [unmark,trace_join]
  refine union_subset ?_ ?_
  · intro z hz
    obtain ⟨hS,i,h₀,h₁⟩ := mem_trace.mp hz
    obtain ⟨b,_,_,hf,_⟩ := h.left i
    exact mem_trace.mpr ⟨hS,b,hf.chain h₀,hf.holds h.ratio.pos.le h₁⟩
  intro z hz
  obtain ⟨hS,i,h₀,h₁⟩ := mem_trace.mp hz
  obtain ⟨b,_,_,hf,_⟩ := h.right i
  exact mem_trace.mpr ⟨hS,b,hf.chain h₀,hf.holds h.ratio.pos.le h₁⟩

theorem expel (hu : edge A B k s.2.val < dist z (center s.1))
    (hv : dist z (center s.1) < A*s.2.val) :
    holds A B (w.2 a) z ∧
      (∀ i, ¬holds A B ((innerPart B s w).2 i) z) ∧
      (∀ i, ¬holds A B ((outerPart B h.ratio.base s w).2 i) z) := by
  obtain ⟨hc,_,hl,_⟩ := h.mark.bounds h.ratio
  have hm : holds A B (w.2 a) z := by
    rw [holds,hc]
    exact ⟨(h.mark.edge_le h.ratio).trans_lt hu,
      hv.trans_le (mul_le_mul_of_nonneg_left hl h.ratio.pos.le)⟩
  refine ⟨hm,fun i hi => ?_,fun i hi => ?_⟩
  · obtain ⟨b,hb,he,hf,_⟩ := h.left i
    by_cases hba : b = a
    · subst b
      have hm' := hi.2
      rw [hf.same,hc,he,(h.mark.low h.ratio hb).2.2] at hm'
      exact hu.not_ge hm'.le
    exact holds_separate (h.legal hba) (hf.holds h.ratio.pos.le hi) hm
  obtain ⟨b,hb,he,hf,_⟩ := h.right i
  by_cases hba : b = a
  · subst b
    have hm' := hi.1
    rw [hf.same,hc,he] at hm'
    exact hv.not_ge ((h.mark.high h.ratio hb).2.2.trans hm').le
  exact holds_separate (h.legal hba) (hf.holds h.ratio.pos.le hi) hm

theorem consume (hg : Covers S) (ht : thick A q (w.2 a)) (hb : MeetsBand A B k s q) :
    (trace A B q S (unmark B h.ratio.base s w)).card < (trace A B q S w).card := by
  obtain ⟨hc,hf,_,_⟩ := h.mark.bounds h.ratio
  rw [thick,hc] at ht
  obtain ⟨z,hz,hu,hv⟩ := hb.hit h.ratio.protect h.ratio.ratio hg
    (ht.trans (max_le_max le_rfl hf))
  obtain ⟨ha,h₁,h₂⟩ := h.expel hu hv
  refine card_lt_card ⟨h.subtrace,fun hh => ?_⟩
  have hz' := hh ((mem_trace (z := z)).mpr ⟨hz,a,h.mark.chain,ha⟩)
  rw [unmark,trace_join,mem_union] at hz'
  rcases hz' with hl|hr
  · obtain ⟨_,i,_,hi⟩ := mem_trace.mp hl
    exact h₁ i hi
  obtain ⟨_,i,_,hi⟩ := mem_trace.mp hr
  exact h₂ i hi

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
