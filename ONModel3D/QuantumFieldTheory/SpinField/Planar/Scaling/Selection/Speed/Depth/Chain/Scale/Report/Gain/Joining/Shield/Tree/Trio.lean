module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Three separate smaller crossings. Each child is
chosen from a fixed grid. Only two will be needed for the next
stage of the enumeration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree

open Finset
open Sweep (State Status exposed)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {G : Grid E}
    {p : T → Prop} {s : State T} {a b i : T} {z y x : E} {r d R : ℝ}
    {m j n : ℕ}

def Child (G : Grid E) (z : E) (r : ℝ) (y : E) :=
  y ∈ G.net z (2*r) (r/256) ∧ dist z y ≤ 3*r

def Far (r : ℝ) (x y : E) := 10*(r/256) < dist x y

theorem Span.child (h : Span B p z r) (hr : 0 < r) (hs : Ready B p s z r j)
    (G : Grid E) {t : ℝ} (hl : 6*r/5 ≤ t) (hu : t ≤ 9*r/5) :
    ∃ y, Child G z r y ∧ Span B p y (r/256) ∧
      t-r/128 ≤ dist z y ∧ dist z y ≤ t+r/128 := by
  obtain ⟨a,b,hc,h₀,h₁⟩ := h
  obtain ⟨i,hi,ha,hb⟩ := hc.middle (z := z) (r := t)
    (by linarith only [h₀,hr,hl]) (by linarith only [h₁,hr,hu])
  have hsmall := hs.small i hi.initial (by unfold Meets; linarith only [ha,hr,hu])
  obtain ⟨y,hy,hd⟩ := G.close (z := z) (x := B.center i) (R := 2*r) (r := r/256)
    (by linarith only [ha,hu,hr,hsmall]) (by positivity)
  have hl' : t-r/128 ≤ dist z y := by
    linarith only [dist_triangle z y (B.center i),hb,hsmall,hd]
  have hu' : dist z y ≤ t+r/128 := by
    linarith only [dist_triangle z (B.center i) y,ha,hsmall,hd,dist_comm y (B.center i)]
  refine ⟨y,⟨hy,by linarith only [hu',hu,hr]⟩,⟨i,b,hi,?_,?_⟩,hl',hu'⟩
  · exact hd.trans (le_add_of_nonneg_right (B.positive i).le)
  linarith only [dist_triangle z y (B.center b),hu',h₁,hr,hu]

theorem Span.trio (h : Span B p z r) (hr : 0 < r) (hs : Ready B p s z r j)
    (G : Grid E) :
    ∃ x y w, (Child G z r x ∧ Span B p x (r/256)) ∧
      (Child G z r y ∧ Span B p y (r/256)) ∧
      (Child G z r w ∧ Span B p w (r/256)) ∧ Far r x y ∧ Far r x w ∧ Far r y w := by
  obtain ⟨x,hx,hx',_,hxu⟩ := h.child hr hs G (t := 6*r/5) le_rfl (by linarith)
  obtain ⟨y,hy,hy',hyl,hyu⟩ := h.child hr hs G (t := 3*r/2) (by linarith) (by linarith)
  obtain ⟨w,hw,hw',hwl,_⟩ := h.child hr hs G (t := 9*r/5) (by linarith) le_rfl
  refine ⟨x,y,w,⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hw,hw'⟩,?_,?_,?_⟩ <;> unfold Far
  · linarith only [hxu,hyl,hr,dist_triangle z x y]
  · linarith only [hxu,hwl,hr,dist_triangle z x w]
  linarith only [hyu,hwl,hr,dist_triangle z y w]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree
end
