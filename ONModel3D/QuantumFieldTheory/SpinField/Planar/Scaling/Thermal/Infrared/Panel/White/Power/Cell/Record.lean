module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Separation

/-! When a parent is visited, answers deposited inside it are erased.
If the visit stops, the newly appended answer has a stopping parent
disjoint from every surviving stopping parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid.Record

open Finset StatisticalMechanics
open Equator.Window.Ramp.Budget.Plan.Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)
    {o : Site} {i : ℕ} {J : Finset (Site × ℕ)} {p : Site × ℕ}

def outside (o : Site) (i : ℕ) (J : Finset (Site × ℕ)) :=
  J.filter fun p => p.1 ∉ t.parent o i

def inside (o : Site) (i : ℕ) (J : Finset (Site × ℕ)) :=
  J.filter fun p => p.1 ∈ t.parent o i

def stop (o : Site) (i : ℕ) (J : Finset (Site × ℕ)) :=
  insert (o,i) (outside t o i J)

def Separated (J : Finset (Site × ℕ)) : Prop :=
  ∀ ⦃p q⦄, p ∈ J → q ∈ J → p ≠ q → Disjoint (t.parent p.1 p.2) (t.parent q.1 q.2)

theorem mem_outside : p ∈ outside t o i J ↔ p ∈ J ∧ p.1 ∉ t.parent o i := mem_filter
theorem mem_inside : p ∈ inside t o i J ↔ p ∈ J ∧ p.1 ∈ t.parent o i := mem_filter

theorem outside_union_inside (o : Site) (i : ℕ) (J : Finset (Site × ℕ)) :
    outside t o i J ∪ inside t o i J = J := by
  ext p
  simp only [mem_union, mem_outside, mem_inside]
  tauto

theorem outside_disjoint_inside (o : Site) (i : ℕ) (J : Finset (Site × ℕ)) :
    Disjoint (outside t o i J) (inside t o i J) :=
  disjoint_left.mpr fun _ hp hq => (mem_outside t |>.mp hp).2 (mem_inside t |>.mp hq).2

theorem outside_next_child (hp : p ∈ outside t o i J) : p.1 ∉ t.child o (i+1) :=
  (mem_outside t |>.mp hp).2

theorem separated_empty : Separated t ∅ := by
  intro p _ hp
  exact (notMem_empty p hp).elim

theorem separated_outside (hJ : Separated t J) :
    Separated t (outside t o i J) := by
  intro p q hp hq hne
  exact hJ ((mem_outside t).mp hp).1 ((mem_outside t).mp hq).1 hne

theorem separated_stop (hJ : Separated t J) (hage : ∀ p ∈ J, p.2 ≤ i) :
    Separated t (stop t o i J) := by
  have hnew {p} (hp : p ∈ outside t o i J) :
      Disjoint (t.parent p.1 p.2) (t.parent o i) :=
    t.parent_disjoint_of_not_mem (hage p ((mem_outside t).mp hp).1) ((mem_outside t).mp hp).2
  intro p q hp hq hne
  rcases mem_insert.mp hp with rfl | hp
  · rcases mem_insert.mp hq with rfl | hq
    · exact (hne rfl).elim
    · exact (hnew hq).symm
  · rcases mem_insert.mp hq with rfl | hq
    · exact hnew hp
    · exact separated_outside t hJ hp hq hne

theorem stop_age (hage : ∀ p ∈ J, p.2 ≤ i) (hp : p ∈ stop t o i J) : p.2 ≤ i := by
  rcases mem_insert.mp hp with rfl | hp
  · exact le_rfl
  · exact hage p ((mem_outside t).mp hp).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid.Record
end
