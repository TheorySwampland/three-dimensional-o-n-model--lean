module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Select
import Mathlib.Tactic.Linarith

/-! Attach one binary tree to each root on a coarse
path. Its leaves are separated from those of every later root.
The first task count and the second pools therefore concatenate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree

open Finset
open Sweep (State Status Witness exposed)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {G : Grid E}
    {p : T → Prop} {s : State T} {a b i : T} {z y x : E} {r d R : ℝ}
    {m j n : ℕ}

variable [Fintype T] {L : List E} {w u v : Witness T}

def forest (G : Grid E) (B : Balls T E) (m n : ℕ) (r : ℝ) :
    List E → Finset (Witness T)
  | [] => {⟨∅,∅,0⟩}
  | z::l => join (family G B m n z r) (forest G B m n r l)

theorem forest_support (h : w ∈ forest G B m n r L) (hr : 0 < r)
    (hi : i ∈ w.low ∨ i ∈ w.high) :
    ∃ y ∈ L, dist y (B.center i) ≤ 5*r := by
  induction L generalizing w with
  | nil =>
    rw [forest,mem_singleton] at h
    simp [h] at hi
  | cons z l ih =>
    rw [forest] at h
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_join.mp h
    obtain ⟨hl,hh⟩ := support hu hr
    have ht : (i ∈ u.low ∨ i ∈ u.high) ∨ (i ∈ v.low ∨ i ∈ v.high) := by
      simp only [merge,mem_union] at hi
      exact hi.elim (fun h => h.imp Or.inl Or.inl) (fun h => h.imp Or.inr Or.inr)
    rcases ht with ht|ht
    · exact ⟨z,List.mem_cons_self,ht.elim (hl i) (hh i)⟩
    obtain ⟨y,hy,he⟩ := ih hv ht
    exact ⟨y,List.mem_cons_of_mem _ hy,he⟩

theorem forest_disjoint (hs : Spaced r (z::L)) (hr : 0 < r)
    (hu : u ∈ family G B m n z r) (hv : v ∈ forest G B m n r L) :
    Disjoint u.low v.low ∧ Disjoint u.high v.high := by
  have hx : ∀ i, (i ∈ u.low ∨ i ∈ u.high) → (i ∈ v.low ∨ i ∈ v.high) → False := by
    intro i hi hi'
    obtain ⟨hl,hh⟩ := support hu hr
    obtain ⟨y,hy,he⟩ := forest_support hv hr hi'
    have hd := (List.pairwise_cons.mp hs).1 y hy
    have hu' := hi.elim (hl i) (hh i)
    linarith only [hd,hu',he,dist_triangle z (B.center i) y,dist_comm y (B.center i)]
  exact ⟨disjoint_left.mpr fun _ h h' => hx _ (.inl h) (.inl h'),
    disjoint_left.mpr fun _ h h' => hx _ (.inr h) (.inr h')⟩

theorem tree_tips (hw : w ∈ family G B m n z r) (hr : 0 < r) : 1 ≤ w.tips := by
  induction n generalizing w z r with
  | zero => simp [family] at hw
  | succ n ih =>
    rcases mem_family.mp hw with (⟨i,hi,rfl⟩|rfl)|⟨x,y,⟨_,_,hf⟩,u,hu,v,hv,rfl⟩
    · simp [point,Witness.tips]
    · simp [group,Witness.tips]
    rw [merge_tips (separate hr hf hu hv).1]
    exact (ih hu (div_pos hr (by norm_num))).trans (Nat.le_add_right _ _)

theorem forest_tips (h : w ∈ forest G B m n r L) (hr : 0 < r) (hs : Spaced r L) :
    L.length ≤ w.tips := by
  induction L generalizing w with
  | nil => exact Nat.zero_le _
  | cons z l ih =>
    rw [forest] at h
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_join.mp h
    rw [merge_tips (forest_disjoint hs hr hu hv).1,List.length_cons,Nat.add_comm]
    exact Nat.add_le_add (tree_tips hu hr) (ih hv (List.pairwise_cons.mp hs).2)

theorem forest_found (G : Grid E) (hm : 0 < m) (hr : 0 < r) (hp : Marked s p)
    (hf : ∀ i, shrink r (n+1) < B.radius i) (hd : ∀ i, p i → B.radius i ≤ shrink r (m+1))
    (hs : Spaced r L) (hv : ∀ z ∈ L, Visit B p r z) :
    ∃ w ∈ forest G B m (n+1) r L, w.Found (2^m) s := by
  induction L with
  | nil =>
    rw [forest]
    exact ⟨⟨∅,∅,0⟩,mem_singleton_self _,by simp [Witness.Found]⟩
  | cons z l ih =>
    obtain ⟨u,hu,hm'⟩ := (hv z List.mem_cons_self).2.win hr hp hm hf hd G
    obtain ⟨v,hv',hn⟩ := ih (List.pairwise_cons.mp hs).2
      (fun y hy => hv y (List.mem_cons_of_mem _ hy))
    rw [forest]
    exact ⟨merge u v,mem_join.mpr ⟨u,hu,v,hv',rfl⟩,
      merge_found (forest_disjoint hs hr hu hv').2 hm' hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree
end
