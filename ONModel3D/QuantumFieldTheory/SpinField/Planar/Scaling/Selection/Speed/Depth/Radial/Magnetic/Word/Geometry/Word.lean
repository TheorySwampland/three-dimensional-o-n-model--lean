module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Point
import Mathlib.Tactic.Linarith

/-! The radius of a magnetic leg is its own normalization unit. The
same convention applies to all the legs of each point template. Keep
these units in the pairwise separation inequalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry

open Network Diagram Cut
open QFTInfra.Foundation (Point radius)
open Finset
open scoped Classical

variable {s : Shape} {A B ε : ℝ} {x : Data s}
    {u v : Atom s} {w z : Multiset (Atom s)} {t : Point 2} {r : ℝ}

def scale (B : ℝ) (x : Data s) (i : Chain s) (j : ℕ) := (x.2 i).2.val * B^j

def unit (B : ℝ) (x : Data s) : Atom s → ℝ
  | .inl i => (x.1 i).2.1.val
  | .inr (i,j,_,_) => scale B x i j

def loc (B : ℝ) (x : Data s) : Atom s → Point 2
  | .inl i => (x.1 i).1
  | .inr (i,j,p,_) => (x.2 i).1 + scale B x i j • p

def color (x : Data s) : Atom s → Fin 2
  | .inl i => (x.1 i).2.2
  | .inr (_,_,_,k) => k

def Allowed : Atom s → Prop
  | .inl _ => True
  | .inr (i,j,p,_) => j < s.2.2 i + 1 ∧ radius p ≤ 4

def Apart (B ε : ℝ) (x : Data s) (u v : Atom s) :=
  ε * (unit B x u + unit B x v) < radius (loc B x u - loc B x v)

def Inside (B ε : ℝ) (x : Data s) (t : Point 2) (r : ℝ) (u : Atom s) :=
  radius (loc B x u - t) + ε * unit B x u ≤ r

def Outside (B ε : ℝ) (x : Data s) (t : Point 2) (r : ℝ) (u : Atom s) :=
  r + ε * unit B x u < radius (loc B x u - t)

structure Safe (B ε : ℝ) (x : Data s) (w : Multiset (Atom s)) : Prop where
  allowed : ∀ u ∈ w, Allowed u
  nodup : w.Nodup
  apart : ∀ u ∈ w, ∀ v ∈ w, u ≠ v → Apart B ε x u v

theorem scale_pos (hB : 0 < B) (x : Data s) (i : Chain s) (j : ℕ) : 0 < scale B x i j :=
  mul_pos (x.2 i).2.property (pow_pos hB _)

theorem unit_pos (hB : 0 < B) (x : Data s) (u : Atom s) : 0 < unit B x u := by
  rcases u with i | ⟨i,j,p,k⟩
  · exact (x.1 i).2.1.property
  exact scale_pos hB x i j

theorem Apart.symm (h : Apart B ε x u v) : Apart B ε x v u := by
  rw [Apart,add_comm,radius_distance_comm]
  exact h

theorem Apart.ne (h : Apart B ε x u v) (hB : 0 < B) (he : 0 ≤ ε) : u ≠ v := by
  rintro rfl
  have hn := mul_nonneg he (add_nonneg (unit_pos hB x u).le (unit_pos hB x u).le)
  have hz : radius (0 : Point 2) = 0 := by simp [radius]
  rw [Apart,sub_self,hz] at h
  exact h.not_ge hn

theorem Outside.apart (ho : Outside B ε x t r u) (hi : Inside B ε x t r v) :
    Apart B ε x u v := by
  unfold Outside at ho
  unfold Inside at hi
  unfold Apart
  linarith only [ho,hi,radius_triangle (loc B x u) (loc B x v) t]

theorem Inside.mono (h : Inside B ε x t r u) {s : ℝ} (hr : r ≤ s) : Inside B ε x t s u :=
  le_trans h hr

theorem Inside.place (h : Inside B ε x t r u) {o : Point 2} {D : ℝ}
    (hd : radius (o-t) + r ≤ D) : Inside B ε x o D u := by
  unfold Inside at h ⊢
  rw [radius_distance_comm o t] at hd
  linarith only [h,hd,radius_triangle (loc B x u) t o]

theorem Inside.apart (h : Inside B ε x t r u) {o : Point 2} {D : ℝ}
    (h' : Inside B ε x o D v) (hd : r + D < radius (t-o)) : Apart B ε x u v := by
  unfold Inside at h h'
  unfold Apart
  rw [radius_distance_comm (loc B x u) t] at h
  linarith only [h,h',hd,radius_triangle t (loc B x u) o,
    radius_triangle (loc B x u) (loc B x v) o]

theorem Safe.add (h : Safe B ε x w) (g : Safe B ε x z) (hB : 0 < B) (he : 0 ≤ ε)
    (hd : ∀ u ∈ w, ∀ v ∈ z, Apart B ε x u v) : Safe B ε x (w+z) := by
  refine ⟨?_,Multiset.nodup_add.mpr ⟨h.nodup,g.nodup,?_⟩,?_⟩
  · intro u hu
    exact (Multiset.mem_add.mp hu).elim (h.allowed u) (g.allowed u)
  · exact Multiset.disjoint_left.mpr fun {u} hu hv => (hd u hu u hv).ne hB he rfl
  intro u hu v hv huv
  rcases Multiset.mem_add.mp hu with hu | hu <;> rcases Multiset.mem_add.mp hv with hv | hv
  · exact h.apart u hu v hv huv
  · exact hd u hu v hv
  · exact (hd v hv u hu).symm
  exact g.apart u hu v hv huv

theorem safe_sum {ι : Type} (I : Finset ι) (w : ι → Multiset (Atom s))
    (hB : 0 < B) (he : 0 ≤ ε) (h : ∀ i ∈ I, Safe B ε x (w i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ u ∈ w i, ∀ v ∈ w j, Apart B ε x u v) :
    Safe B ε x (∑ i ∈ I, w i) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨by simp,by simp,by simp⟩
  | @insert i I hi ih =>
    have hm (j : ι) (hj : j ∈ I) : j ∈ insert i I := mem_insert_of_mem hj
    have hs := ih (fun j hj => h j (hm j hj)) fun j hj k hk => hd j (hm j hj) k (hm k hk)
    rw [sum_insert hi]
    refine (h i (mem_insert_self _ _)).add hs hB he ?_
    intro u hu v hv
    obtain ⟨j,hj,hv⟩ := Multiset.mem_sum.mp hv
    exact hd i (mem_insert_self _ _) j (hm j hj) (fun h => hi (h ▸ hj)) u hu v hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry
end
