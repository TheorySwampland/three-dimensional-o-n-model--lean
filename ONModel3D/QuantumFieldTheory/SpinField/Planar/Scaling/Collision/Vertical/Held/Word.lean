module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Held

/-! Insertion and separation at a site in the region keep every leg of
both replica words inside the region, in either orientation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open Cloud (held held_power held_tensor InSet atom)
open Replica.Free (Dose)

variable {A : Set Site} {x v : Dose} {l : Site}

theorem held_core (hx : (x.support : Set Site) ⊆ A) (o : Bool) (i j : ℕ) :
    held A (core o x i j) := by
  unfold core
  split <;> exact held_power hx _ _

theorem held_separate (hx : (x.support : Set Site) ⊆ A) (hv : (v.support : Set Site) ⊆ A)
    (o : Bool) (i j : ℕ) : held A (separate o x v i j) := by
  have hp := InSet.cons hx (InSet.replicate hx j)
  have hq := InSet.replicate hx i
  have hn := InSet.singleton hv
  unfold separate pair
  split
  · exact held_tensor hp InSet.nil hq hn
  · exact held_tensor hq hn hp InSet.nil

theorem held_splitDiff (hx : (x.support : Set Site) ⊆ A) (hl : l ∈ A)
    (o : Bool) (i j : ℕ) : held A (splitDiff o x i j l) := by
  have ha : ((atom l).support : Set Site) ⊆ A := by
    rw [atom, Finsupp.support_single _ one_ne_zero, Finset.coe_singleton]
    exact Set.singleton_subset_iff.mpr hl
  exact ((held_core hx o i j).insertAt hl o).sub (held_separate hx ha o i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
