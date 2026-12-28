module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Probability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Peel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Mono

/-! # Support and boundary conditions of a partially inspected collar -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology
open Classical

open WallGate WallGate.Angle
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal)

namespace Stage

variable {A Ω U D : Finset Site} {m : Stage} {ω τ : BondState A}
    {H : Finset (BondState A)}

structure Good (m : Stage) (A Ω : Finset Site) : Prop where
  sub : m.V ⊆ A
  inc : A ⊆ Ω
  keep : ∀ x ∈ m.V, ∀ y ∈ m.V, Band.retain m.s m.L x y
  both : ∀ x ∈ A, ∀ y ∈ A, Band.retain m.s m.L x y → (x ∈ m.V ↔ y ∈ m.V)
  stay : ∀ x ∈ m.V, x ∉ m.F → ∀ y ∈ Ω, dist x y ≤ 1 → y ∈ m.V

theorem Good.valid (h : m.Good A Ω) :
    m.Valid m.V (Finset.univ : Finset (BondState A)) where
  subset := Finset.Subset.refl _
  stable := fun _ _ _ _ => Finset.mem_univ _
  sealed := by
    intro ω _ x hx y hxy
    refine (Band.preserve (P := fun z => z ∈ m.V) ?_ hxy).mp hx
    intro e he
    have he' := mem_internal.mp e.property
    exact h.both _ he'.1 _ he'.2 ((Band.record_true _).mp he).1

theorem Valid.congr (h : m.Valid U H) (he : m.agrees U ω τ) : ω ∈ H ↔ τ ∈ H :=
  ⟨fun hw => h.stable ω hw τ he, fun ht => h.stable τ ht ω he.symm⟩

theorem hit_congr (he : ω m.i = τ m.i) : m.hit U D ω ↔ m.hit U D τ := by
  simp only [hit_iff, reaches, link, connected, Band.record, he]

def restrictTable (h : A ⊆ Ω) (d : Table Ω) : BondState A :=
  fun _ => d ∘ includeBond h

def inside (U : Finset Site) (e : ↥(internalBonds Ω)) : Prop :=
  e.val.1 ∈ U ∧ target e.val ∈ U

theorem Valid.restrict (h : m.Valid U H) (ha : A ⊆ Ω) (b d : Table Ω) :
    restrictTable ha (FK.splice (inside U) b d) ∈ H ↔ restrictTable ha d ∈ H := by
  refine h.congr (fun e he => ?_)
  exact ite_eq_right (show ¬ inside U (includeBond ha e) from he)

def middle (Ω U D F : Finset Site) :=
  region Ω U \ (region Ω (U ∩ D) ∪ region Ω (U ∩ F))

theorem mem_middle {e : ↥Ω} :
    e ∈ middle Ω U D m.F ↔ e.val ∈ U ∧ e.val ∉ D ∧ e.val ∉ m.F := by
  simp only [middle, Finset.mem_sdiff, mem_region, Finset.mem_union, Finset.mem_inter]
  tauto

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail
end
