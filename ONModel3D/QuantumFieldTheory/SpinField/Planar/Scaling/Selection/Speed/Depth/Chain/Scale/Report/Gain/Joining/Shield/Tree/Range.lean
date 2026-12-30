module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Trio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Eligible radii at a node and their behavior under
descent. The upper threshold for a second mark stays fixed until
the end of a delay interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree

open Finset
open Sweep (State Status exposed)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {G : Grid E}
    {p : T → Prop} {s : State T} {a b i : T} {z y x : E} {r d R : ℝ}
    {m j n : ℕ}

def InBox (B : Balls T E) (z : E) (r : ℝ) (I : Finset T) :=
  ∀ i ∈ I, dist z (B.center i) ≤ 5*r

variable {I J : Finset T}

theorem InBox.parent (h : InBox B y (r/256) I) (hr : 0 < r) (hy : Child G z r y) :
    InBox B z r I := by
  intro i hi
  linarith only [dist_triangle z y (B.center i),h i hi,hy.2,hr]

theorem InBox.separate (h : InBox B x (r/256) I) (h' : InBox B y (r/256) J)
    (hf : Far r x y) : Disjoint I J := by
  refine disjoint_left.mpr fun i hi hj => ?_
  unfold Far at hf
  linarith only [h i hi,h' i hj,hf,dist_triangle x (B.center i) y,dist_comm y (B.center i)]

variable [Fintype T]

def eligible (B : Balls T E) (z : E) (r : ℝ) (n : ℕ) :=
  univ.filter fun i => dist z (B.center i) ≤ 5*r ∧
    shrink r (n+1) < B.radius i ∧ B.radius i ≤ r/256

def obstruct (B : Balls T E) (s : State T) (z : E) (r : ℝ) (n : ℕ) :=
  (eligible B z r n).filter fun i => exposed (s i)

theorem mem_eligible :
    i ∈ eligible B z r n ↔ dist z (B.center i) ≤ 5*r ∧
      shrink r (n+1) < B.radius i ∧ B.radius i ≤ r/256 := by
  simp [eligible]

theorem box_eligible (B : Balls T E) (z : E) (r : ℝ) (n : ℕ) :
    InBox B z r (eligible B z r n) :=
  fun _ hi => (mem_eligible.mp hi).1

theorem box_obstruct (B : Balls T E) (s : State T) (z : E) (r : ℝ) (n : ℕ) :
    InBox B z r (obstruct B s z r n) :=
  fun _ hi => (mem_eligible.mp (mem_filter.mp hi).1).1

theorem obstruct_subset (hy : Child G z r y) (hr : 0 < r) :
    obstruct B s y (r/256) n ⊆ obstruct B s z r (n+1) := by
  intro i hi
  obtain ⟨hi,hm⟩ := mem_filter.mp hi
  obtain ⟨_,hl,hu⟩ := mem_eligible.mp hi
  refine mem_filter.mpr ⟨mem_eligible.mpr
    ⟨(box_eligible B _ _ _).parent hr hy i hi,?_,?_⟩,hm⟩
  · rwa [shrink_succ]
  linarith only [hu,hr]

theorem Ready.advance (h : Ready B p s z r (j+1)) (hr : 0 < r) (hp : Marked s p)
    (hn : ¬∃ i ∈ eligible B z r 1, s i = .first) (hy : Child G z r y) :
    Ready B p s y (r/256) j := by
  have he : ∀ i, p i → Meets B y (r/256) i → exposed (s i) →
      B.radius i ≤ shrink (r/256) (j+1) := by
    intro i hi hm hx
    rw [← shrink_succ]
    exact h.delayed i hi (hm.parent hr hy.2) hx
  refine ⟨?_,he⟩
  intro i hi hm
  rcases hp i hi with hs|hs
  · have ht := hm.parent hr hy.2
    by_contra! hl
    refine hn ⟨i,mem_eligible.mpr ⟨h.near hr hi ht,?_,h.small i hi ht⟩,hs⟩
    rw [shrink_succ,shrink_succ,shrink,pow_zero,div_one]
    exact hl
  refine (he i hi hm hs).trans ?_
  rw [shrink_succ]
  exact shrink_le (by positivity) _

theorem Ready.restart (h : Ready B p s z r 0) (hr : 0 < r)
    (hn : (obstruct B s z r m).card < 2^0) : Ready B p s z r m := by
  refine ⟨h.small,?_⟩
  intro i hi hm hx
  by_contra! hl
  have hu : i ∈ obstruct B s z r m :=
    mem_filter.mpr ⟨mem_eligible.mpr ⟨h.near hr hi hm,hl,h.small _ hi hm⟩,hx⟩
  exact hn.not_ge (by simpa using card_pos.mpr ⟨i,hu⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree
end
