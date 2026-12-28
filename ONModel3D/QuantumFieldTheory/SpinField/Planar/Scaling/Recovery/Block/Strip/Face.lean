module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Piece

/-! Use the signed normal coordinate measured from the last known
layer. Increasing this coordinate always points into the layers
being added to the observation. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip

open StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report.Layer
open Ramp (mem_rect)

structure Face where
  axis : Fin 3
  pos : Bool
  level : ℤ
  edge : Site × Site

namespace Face

variable (d : Face) {x : Site} {a k n : ℕ}

def height (x : Site) : ℤ :=
  (if d.pos then x d.axis else -x d.axis) - d.level

def row (p : ℕ) (x : Site) : Prop :=
  ∀ i, i ≠ d.axis → d.edge.1 i - p ≤ x i ∧ x i ≤ d.edge.2 i + p

def limits (l u : ℤ) (p : ℕ) : Site × Site :=
  (fun i => if i = d.axis then (if d.pos then d.level+l else -(d.level+u))
    else d.edge.1 i - p,
   fun i => if i = d.axis then (if d.pos then d.level+u else -(d.level+l))
    else d.edge.2 i + p)

theorem mem_limits {l u : ℤ} {p : ℕ} :
    x ∈ rect (d.limits l u p) ↔ l ≤ d.height x ∧ d.height x ≤ u ∧ d.row p x := by
  rw [mem_rect]
  constructor
  · intro h
    have hh := h d.axis
    have hh' : l ≤ d.height x ∧ d.height x ≤ u := by
      cases he : d.pos <;> simp [limits,height,he] at hh ⊢ <;> omega
    exact ⟨hh'.1,hh'.2,fun i hi => by simpa [limits,hi] using h i⟩
  rintro ⟨hl,hu,hr⟩ i
  by_cases hi : i = d.axis
  · subst i
    cases he : d.pos <;> simp [limits,height,he] at hl hu ⊢ <;> omega
  simpa [limits,hi] using hr i hi

def slab (a : ℕ) := rect (d.limits 1 a 0)

def guard (n : ℕ) := rect (d.limits (-n) n n)

theorem mem_slab :
    x ∈ d.slab a ↔ 1 ≤ d.height x ∧ d.height x ≤ a ∧ d.row 0 x :=
  d.mem_limits

theorem mem_guard :
    x ∈ d.guard n ↔ -(n : ℤ) ≤ d.height x ∧ d.height x ≤ n ∧ d.row n x :=
  d.mem_limits

theorem slab_zero : d.slab 0 = ∅ := by
  ext x
  rw [mem_slab]
  simp
  omega

theorem slab_mono (h : a ≤ k) : d.slab a ⊆ d.slab k := by
  intro x hx
  rw [mem_slab] at hx ⊢
  exact ⟨hx.1,by omega,hx.2.2⟩

theorem row_mono (h : a ≤ k) (hx : d.row a x) : d.row k x := by
  intro i hi
  have := hx i hi
  omega

theorem slab_subset (h : a ≤ n) : d.slab a ⊆ d.guard n := by
  intro x hx
  rw [mem_guard]
  rw [mem_slab] at hx
  exact ⟨by omega,by omega,d.row_mono (Nat.zero_le _) hx.2.2⟩

def offset (a : ℕ) : Site := Pi.single d.axis (if d.pos then (a:ℤ) else -a)

theorem height_add (a : ℕ) (x : Site) : d.height (d.offset a + x) = d.height x + a := by
  cases h : d.pos <;> simp [height,offset,h] <;> omega

theorem row_add (a p : ℕ) (x : Site) :
    d.row p (d.offset a + x) ↔ d.row p x := by
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  simp [offset,hi]

theorem translate (a k : ℕ) :
    move (d.offset a) (d.slab k) = d.slab (a+k) \ d.slab a := by
  ext x
  obtain ⟨y,rfl⟩ := (Equiv.addLeft (d.offset a)).surjective x
  change d.offset a+y ∈ _ ↔ d.offset a+y ∈ _
  rw [mem_move,Finset.mem_sdiff,mem_slab,mem_slab,mem_slab,height_add,row_add]
  push_cast
  grind

end Face
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip
