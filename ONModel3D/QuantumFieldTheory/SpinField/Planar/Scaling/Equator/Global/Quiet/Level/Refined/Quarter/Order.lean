module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Turn the two halves of a word around the upper rim.
Each time an insertion reaches angle π it moves from the end
of the first list to the end of the second. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter

open Set Real

variable {ι : Type*} {l k : List (ℝ × ι)} {i : ι} {s t θ : ℝ}

def Before (θ : ℝ) (l : List (ℝ × ι)) : Prop :=
  Ordered l ∧ ∀ p ∈ l, π-θ ≤ p.1

def After (θ : ℝ) (k : List (ℝ × ι)) : Prop :=
  Ordered k ∧ ∀ p ∈ k, θ ≤ p.1

def reflect (θ : ℝ) (l : List (ℝ × ι)) : List (ℝ × ι) :=
  l.reverse.map (fun p => (2*π-θ-p.1,p.2))

def fold (θ : ℝ) (l k : List (ℝ × ι)) := shift (-θ) k ++ reflect θ l

theorem fold_empty (θ : ℝ) (k : List (ℝ × ι)) : fold θ [] k = shift (-θ) k := by
  simp [fold,reflect]

theorem shift_drop (h : After θ k) (hs : s ∈ Icc (0:ℝ) θ) : Ordered (shift (-s) k) := by
  exact h.1.shift fun p hp => ⟨by linarith only [h.2 p hp,hs.2],
    by linarith only [(h.1.1 p hp).2,hs.1]⟩

theorem after_append (h : After θ k) (ht : θ ≤ π) (hs : s ∈ Icc (0:ℝ) θ) (i : ι) :
    After (θ-s) (shift (-s) k ++ [(π,i)]) := by
  have hu := shift_drop h hs
  refine ⟨⟨?_,List.pairwise_append.mpr ⟨hu.2,by simp,?_⟩⟩,?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hc|hc
    · exact hu.1 p hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨pi_pos.le,le_rfl⟩
  · intro p hp q hq
    obtain rfl := List.mem_singleton.mp hq
    exact (hu.1 p hp).2
  intro p hp
  rcases List.mem_append.mp hp with hc|hc
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
    change θ-s ≤ q.1 + -s
    linarith only [h.2 q hq]
  obtain rfl := List.mem_singleton.mp hc
  exact (sub_le_self θ hs.1).trans ht

theorem before_last (h : Before θ (l ++ [(t,i)])) : π-t ∈ Icc 0 θ := by
  have hi : (t,i) ∈ l ++ [(t,i)] := by simp
  exact ⟨sub_nonneg.mpr (h.1.1 _ hi).2,sub_le_comm.mp (h.2 _ hi)⟩

theorem shift_last (h : Before θ (l ++ [(t,i)])) :
    Ordered (shift (π-t) (l ++ [(t,i)])) := by
  refine h.1.shift fun p hp => ⟨add_nonneg (h.1.1 p hp).1 (before_last h).1,?_⟩
  have hu : p.1 ≤ t := by
    rcases List.mem_append.mp hp with hj|hj
    · exact (List.pairwise_append.mp h.1.2).2.2 p hj (t,i) (List.mem_singleton.mpr rfl)
    obtain rfl := List.mem_singleton.mp hj
    exact le_rfl
  linarith only [hu]

theorem shift_end (l : List (ℝ × ι)) (i : ι) (t : ℝ) :
    shift (π-t) (l ++ [(t,i)]) = shift (π-t) l ++ [(π,i)] := by
  simp only [shift,List.map_append,List.map_cons,List.map_nil,show t+(π-t) = π by ring]

theorem before_drop (h : Before θ (l ++ [(t,i)])) :
    Before (θ-(π-t)) (shift (π-t) l) := by
  have ho := shift_last h
  rw [shift_end] at ho
  refine ⟨⟨fun _ hp => ho.1 _ (List.mem_append_left _ hp),
    (List.pairwise_append.mp ho.2).1⟩,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  change _ ≤ q.1 + (π-t)
  linarith only [h.2 q (List.mem_append_left _ hq)]

theorem fold_end (l k : List (ℝ × ι)) (i : ι) (t θ : ℝ) :
    fold (θ-(π-t)) (shift (π-t) l) (shift (-(π-t)) k ++ [(π,i)]) =
      fold θ (l ++ [(t,i)]) k := by
  have h₁ : reflect (θ-(π-t)) (shift (π-t) l) = reflect θ l := by
    rw [reflect,reflect,shift,← List.map_reverse,List.map_map]
    exact List.map_congr_left fun p _ => Prod.ext (by simp; ring) rfl
  rw [fold,fold,h₁]
  have h₂ (r : ℝ) (x y : List (ℝ × ι)) :
      shift r (x ++ y) = shift r x ++ shift r y := List.map_append
  rw [h₂,shift_shift,show -(π-t) + -(θ-(π-t)) = -θ by ring,List.append_assoc]
  simp only [reflect,List.reverse_append,List.reverse_singleton,
    List.map_cons,List.map_nil,shift,List.singleton_append]
  rw [show π + -(θ-(π-t)) = 2*π-θ-t by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
