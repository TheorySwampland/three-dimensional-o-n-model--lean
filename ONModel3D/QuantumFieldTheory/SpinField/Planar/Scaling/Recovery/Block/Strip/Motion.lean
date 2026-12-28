module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Definition

/-! A single face changes by the same finite strip on the inside
and outside. The normal coordinates run in opposite directions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip

open Stress.Fixed.Construction.Displacement.Report.Layer
open Ramp (mem_rect)

structure Motion where
  edge : Site × Site
  axis : Fin 3
  pos : Bool
  step : ℕ

namespace Motion

variable (t : Motion) {x : Site}

def enlarged : Site × Site :=
  if t.pos then
    (t.edge.1,Function.update t.edge.2 t.axis (t.edge.2 t.axis + t.step))
  else
    (Function.update t.edge.1 t.axis (t.edge.1 t.axis - t.step),t.edge.2)

def face (out : Bool) : Face :=
  let u := if t.pos then t.edge.2 t.axis else -t.edge.1 t.axis
  ⟨t.axis, if out then !t.pos else t.pos, if out then -u-t.step-1 else u, t.edge⟩

def length : ℤ := t.edge.2 t.axis - t.edge.1 t.axis + 1

def distance (x : Site) : ℤ := if t.pos then x t.axis - t.edge.2 t.axis else t.edge.1 t.axis - x t.axis

theorem height (out : Bool) (x : Site) :
    (t.face out).height x = if out then t.step+1-t.distance x else t.distance x := by
  cases out <;> cases h : t.pos <;> simp [face,Face.height,distance,h] <;> omega

theorem mem_old (out : Bool) :
    x ∈ rect t.edge ↔
      1-t.length ≤ t.distance x ∧ t.distance x ≤ 0 ∧ (t.face out).row 0 x := by
  rw [mem_rect]
  constructor
  · intro h
    have hu := h t.axis
    have he : 1-t.length ≤ t.distance x ∧ t.distance x ≤ 0 := by
      unfold length distance
      split <;> omega
    exact ⟨he.1,he.2,fun i _ => by simpa [face] using h i⟩
  rintro ⟨hl,hu,hr⟩ i
  by_cases hi : i = t.axis
  · subst i
    cases h : t.pos <;> simp [length,distance,h] at hl hu <;> omega
  simpa [face] using hr i hi

theorem mem_new (out : Bool) :
    x ∈ rect t.enlarged ↔
      1-t.length ≤ t.distance x ∧ t.distance x ≤ t.step ∧ (t.face out).row 0 x := by
  rw [mem_rect]
  constructor
  · intro h
    have hu := h t.axis
    have he : 1-t.length ≤ t.distance x ∧ t.distance x ≤ t.step := by
      cases hv : t.pos <;> simp [length,distance,enlarged,hv] at hu ⊢ <;> omega
    refine ⟨he.1,he.2,fun i hi => ?_⟩
    change i ≠ t.axis at hi
    cases hv : t.pos <;> simpa [face,enlarged,hv,hi] using h i
  rintro ⟨hl,hu,hr⟩ i
  by_cases hi : i = t.axis
  · subst i
    cases h : t.pos <;> simp [length,distance,enlarged,h] at hl hu ⊢ <;> omega
  cases h : t.pos <;> simpa [face,enlarged,h,hi] using hr i hi

theorem included : rect t.edge ⊆ rect t.enlarged := by
  intro y hy
  rw [t.mem_old false] at hy
  exact (t.mem_new false).mpr ⟨hy.1,by omega,hy.2.2⟩

theorem difference (hl : 0 ≤ t.length) (out : Bool) :
    (t.face out).slab t.step = rect t.enlarged \ rect t.edge := by
  ext y
  rw [Face.mem_slab,t.height,Finset.mem_sdiff,t.mem_new out,t.mem_old out]
  cases out <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> grind

variable {n : ℕ} {out : Bool}

theorem distance_bound (hk : t.step ≤ n) (hx : x ∈ (t.face out).guard (4*n)) :
    -4*(n:ℤ) ≤ t.distance x ∧ t.distance x ≤ 5*n+1 := by
  rw [Face.mem_guard,t.height] at hx
  cases out <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hx <;> omega

theorem inside (hn : 1 ≤ n) (hk : t.step ≤ n) (hl : 100*(n:ℤ) ≤ t.length) :
    (t.face false).Local n false (rect t.edge) := by
  intro y hy
  have he := t.distance_bound hk hy
  rw [t.mem_old false,t.height]
  simp only [Bool.false_eq_true,ite_false,false_and,or_false]
  grind

theorem outside (hn : 1 ≤ n) (hk : t.step ≤ n) (hl : 100*(n:ℤ) ≤ t.length)
    {Ω : Finset Site} (hΩ : (t.face true).guard (4*n) ⊆ Ω) :
    (t.face true).Local n true (Ω \ rect t.enlarged) := by
  intro y hy
  have he := t.distance_bound hk hy
  rw [Finset.mem_sdiff,t.mem_new true,t.height]
  have := hΩ hy
  grind

end Motion
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip
