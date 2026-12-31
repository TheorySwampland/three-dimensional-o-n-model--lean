module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Reach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The middle comparison occupies the central third of the parent
box. Its scale is smaller by a fixed factor. All nominal hits and
their collars fit in the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset
open March (Band Zone)
open Shield.Tree (Balls shrink roots)
open Frontier (Layout)
open scoped Classical

variable {T : Type} {R a t : ℝ} {k h m : ℕ} {L : Layout T} {i j : T}

theorem spacing_eq (hh : 0 < h) (t : ℝ) : 100*h*spacing t h = t :=
  mul_div_cancel₀ _ (by positivity)

theorem spacing_small (hh : 0 < h) (ht : 0 < t) :
    0 < spacing t h ∧ spacing t h ≤ t/100 := by
  have h₁ : 1 ≤ (h:ℝ) := Nat.one_le_cast.mpr hh
  have hp : 0 < spacing t h := by unfold spacing; positivity
  exact ⟨hp,by linarith only [spacing_eq hh t,mul_le_mul_of_nonneg_right h₁ hp.le]⟩

namespace Mesh

variable (G : Mesh T R k)

def width (i : T) := R*G.side i

def limit (i : T) := 2*G.width i/3

def middle (use : T → Prop) (i : T) : Zone G.balls :=
  ⟨use,G.center i,19*G.width i/30⟩

theorem width_pos (i : T) : 0 < G.width i :=
  mul_pos (zero_lt_one.trans_le G.large) (G.positive i)

theorem limit_pos (i : T) : 0 < G.limit i := by
  unfold limit
  have := G.width_pos i
  positivity

theorem wide (i : T) : 5000*G.width i ≤ G.balls.radius i := by
  unfold width
  rw [← mul_assoc]
  exact G.paid i

theorem nested (hi : dist (G.center i) (G.center j) ≤ G.limit i)
    (hj : 3*G.side j ≤ G.side i) (u : T) (hu : G.apart i u) : G.apart j u := by
  have hR := zero_lt_one.trans_le G.large
  have he := mul_le_mul_of_nonneg_left hj hR.le
  unfold apart at *
  unfold limit width at hi
  linarith only [hu,hi,he,mul_pos hR (G.positive i),
    dist_triangle (G.center i) (G.center j) (G.center u)]

theorem inside [Fintype T] {n : ℕ} {S : Finset T} {ok : Finset T → Prop}
    (hh : 0 < h)
    (hs : S ∈ Sweep.choices (roots grid G.balls m n (G.center i) (G.limit i)
      (Lattice.spacing (G.limit i) h) h) ok) (hj : j ∈ S) :
    dist (G.center i) (G.center j) + 2*G.width j ≤ G.width i := by
  obtain ⟨hp,ht⟩ := spacing_small hh (G.limit_pos i)
  obtain ⟨hx,hy⟩ := listed (G.limit_pos i).le hp hs hj
  have he := spacing_eq hh (G.limit i)
  change dist (G.center i) (G.center j) ≤ _ at hx
  linarith only [hx,hy,ht,he,G.wide j,G.width_pos i,show G.limit i = 2*G.width i/3 from rfl]

theorem inner_band [Fintype T] (hh : 0 < h) (hm : 0 < m) (i : T) (use : T → Prop)
    (hL : ∀ i j, L.apart i j ↔ G.apart i j)
    (hf : ∀ j, use j → span R k m*G.side j ≤ Lattice.spacing (G.limit i) h) :
    ∃ n, Band (G.middle use i) L m n h (G.limit i) (Lattice.spacing (G.limit i) h)
      (11*G.width i/30) := by
  let r := Lattice.spacing (G.limit i) h
  obtain ⟨hp,ht⟩ := spacing_small hh (G.limit_pos i)
  obtain ⟨n,hn⟩ := bottom G.balls r
  refine ⟨n,⟨?_,?_,?_⟩,hp,hm,hn,G.spacing hL _⟩
  · intro j hj
    exact (le_div_iff₀ (by positivity : 0 < (256:ℝ)^(m+1))).mpr ((G.span_le _ _).trans (hf j hj))
  · change 19*G.width i/30 + shrink r (m+1) ≤ G.limit i
    unfold r
    linarith only [Tree.shrink_le hp (m+1),ht,G.width_pos i,show G.limit i = 2*G.width i/3 from rfl]
  change 11*G.width i/30 + 2*shrink r (m+1) + (16*(h:ℝ)+4)*r ≤ 19*G.width i/30
  unfold r
  linarith only [Tree.shrink_le hp (m+1),ht,spacing_eq hh (G.limit i),
    G.width_pos i,show G.limit i = 2*G.width i/3 from rfl]

end Mesh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
