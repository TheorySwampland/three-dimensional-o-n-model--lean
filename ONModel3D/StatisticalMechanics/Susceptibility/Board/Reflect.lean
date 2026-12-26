module

public import ONModel3D.StatisticalMechanics.Susceptibility.Board.Reindex
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.BondPlane

/-! A bond-plane reflection reindexes the oriented torus edges, reversing the normal ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Board

open Finset MeasureTheory Filter PhaseDiagram
open FixedCenter.Large
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h t : ℝ} {k r R : ℕ}

open StatMech.FrontierA

abbrev Arc (k : ℕ) := DyadicTorus k × Fin 3

abbrev tip (e : Arc k) := FixedCenter.Large.target (dyadicProjection k) e

theorem tip_eq (e : Arc k) : tip e = e.1 + isingTorusStep e.2 := by
  rw [tip,FixedCenter.Large.target,dyadicProjection_step]
  rfl

def flipVertex (d : Fin 3) : Equiv.Perm (DyadicTorus k) :=
  ⟨isingTorusReflectSite d,isingTorusReflectSite d,
    isingTorusReflectSite_involutive d,isingTorusReflectSite_involutive d⟩

theorem flip_flip (d : Fin 3) (x : DyadicTorus k) :
    flipVertex d (flipVertex d x) = x :=
  isingTorusReflectSite_involutive _ _

def flipEdge (d : Fin 3) (e : Arc k) : Arc k :=
  (if e.2 = d then flipVertex d (tip e) else flipVertex d e.1, e.2)

theorem flip_same (d : Fin 3) (e : Arc k) (he : e.2 = d) :
    (flipEdge d e).1 = flipVertex d (tip e) ∧ tip (flipEdge d e) = flipVertex d e.1 := by
  have h : flipVertex d (tip e) = flipVertex d e.1 - isingTorusStep d := by
    rw [tip_eq,he]
    exact isingTorusReflectSite_add_step_same d e.1
  rw [tip_eq (flipEdge d e)]
  simp only [flipEdge, he, ite_true, h, sub_add_cancel, and_self]

theorem flip_other (d : Fin 3) (e : Arc k) (he : e.2 ≠ d) :
    (flipEdge d e).1 = flipVertex d e.1 ∧ tip (flipEdge d e) = flipVertex d (tip e) := by
  rw [tip_eq,tip_eq]
  simp only [flipEdge, he, ite_false, true_and]
  exact (isingTorusReflectSite_add_step_of_ne d e.2 he e.1).symm

theorem flip_involution (d : Fin 3) : Function.Involutive (flipEdge (k := k) d) := by
  intro e
  refine Prod.ext ?_ rfl
  by_cases he : e.2 = d
  · rw [(flip_same d (flipEdge d e) he).1, (flip_same d e he).2, flip_flip]
  rw [(flip_other d (flipEdge d e) he).1, (flip_other d e he).1, flip_flip]

def reflectEdges (d : Fin 3) : Equiv.Perm (Arc k) :=
  ⟨flipEdge d,flipEdge d,flip_involution d,flip_involution d⟩

theorem relabel_mirror (d : Fin 3) :
    Relabel Prod.fst (tip (k := k)) (flipVertex d) (reflectEdges d) := by
  intro e
  by_cases h : e.2 = d
  · exact Or.inr (flip_same d e h)
  exact Or.inl (flip_other d e h)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Board
end
