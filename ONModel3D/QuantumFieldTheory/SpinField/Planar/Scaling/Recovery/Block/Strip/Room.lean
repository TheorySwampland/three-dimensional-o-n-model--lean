module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Cost

/-! The same separation margin works for every order of advancing
the six faces. Previously advanced faces change only the transverse
sizes of the next strip. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip.Motion

open Stress.Fixed.Construction.Displacement.Report.Layer
open Ramp (mem_rect)

variable (t : Motion) {e : Site × Site} {n M : ℕ}

@[expose] def Between (e : Site × Site) : Prop :=
  ∀ i, e.1 i - t.step ≤ t.edge.1 i ∧ t.edge.1 i ≤ e.1 i ∧
    e.2 i ≤ t.edge.2 i ∧ t.edge.2 i ≤ e.2 i + t.step

theorem long (h : t.Between e) (hs : Size e n M) : 100*(n:ℤ) ≤ t.length := by
  have he := h t.axis
  have hw := hs t.axis
  unfold length
  omega

theorem fits (h : t.Between e) (hs : Size e n M) (hk : t.step ≤ n) (out : Bool) :
    (t.face out).Fits n M := by
  intro i _
  have he := h i
  have hw := hs i
  change t.edge.2 i - t.edge.1 i + 1 ≤ _
  omega

theorem guarded (h : t.Between e) (hs : Size e n M)
    (hn : 1 ≤ n) (hk : t.step ≤ n) (out : Bool) :
    (t.face out).guard (4*n) ⊆ rect (inflate e (12*n)) := by
  intro x hx
  refine mem_rect.mpr fun i => ?_
  have he := h i
  simp only [inflate]
  by_cases hi : i = t.axis
  · subst i
    have hu := t.distance_bound hk hx
    have hw := hs t.axis
    unfold distance at hu
    split at hu <;> omega
  have hr := ((t.face out).mem_guard.mp hx).2.2 i hi
  simp only [face] at hr
  omega

theorem avoided (h : t.Between e) (hn : 1 ≤ n) (hk : t.step ≤ n) (out : Bool) :
    Disjoint (rect (erode e (12*n))) ((t.face out).guard (4*n)) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have hu := t.distance_bound hk hy
  have he := h t.axis
  have hs := mem_rect.mp hx t.axis
  simp only [erode] at hs
  unfold distance at hu
  split at hu <;> omega

theorem reaches (h : t.Between e) (hk : t.step ≤ n) :
    rect t.enlarged ⊆ rect (inflate e (12*n)) := by
  intro x hx
  refine mem_rect.mpr fun i => ?_
  have hs := mem_rect.mp hx i
  have he := h i
  by_cases hi : i = t.axis
  · subst i
    cases hv : t.pos <;> simp [inflate,enlarged,hv] at hs ⊢ <;> omega
  cases hv : t.pos <;> simp [inflate,enlarged,hv,hi] at hs ⊢ <;> omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip.Motion
