module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Density
import Mathlib.Tactic.Ring

/-! On a fiber of the observed annulus, exchange only the sites
outside the outer cube. The conditional density on the inner cube
is unchanged, and the exterior marginal exchanges exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar

open Filter Finset Reference
open scoped Classical Topology

open Recovery.Letter (Word)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open Reflect.Readout (Reads Represents expect)
open Carrier (extend restrict_extend)
open Division (Separates)

variable {A : Type} {w n N : ℕ} {S X Y : Finset Site} {x y : Word A N}
    {f g : (Site → A) → ℝ}

def swap (n : ℕ) (x y : Word A N) : Word A N := fun i =>
  if i.val ∈ box n then x i else y i

theorem swap_twice (x y : Word A N) : swap n (swap n x y) (swap n y x) = x := by
  funext i
  by_cases hi : i.val ∈ box n <;> simp [swap,hi]

theorem swap_key (hS : S ⊆ box N) (n : ℕ) (he : project hS x = project hS y) :
    project hS (swap n x y) = project hS x := by
  funext i
  let j : ↥(box N) := ⟨i.val,hS i.property⟩
  change swap n x y j = x j
  by_cases h : j.val ∈ box n
  · exact ite_eq_left h
  · exact (ite_eq_right h).trans (congrFun he i).symm

theorem outside (hS : S ⊆ box N) (hs : box n \ box w ⊆ S)
    (he : project hS x = project hS y) :
    project (sdiff_subset : box N \ box w ⊆ box N) (swap n x y) = project sdiff_subset y := by
  funext i
  let j : ↥(box N) := ⟨i.val,(mem_sdiff.mp i.property).1⟩
  change swap n x y j = y j
  by_cases hj : j.val ∈ box n
  · have hi := hs (mem_sdiff.mpr ⟨hj,(mem_sdiff.mp i.property).2⟩)
    exact (ite_eq_left hj).trans (congrFun he ⟨i.val,hi⟩)
  · exact ite_eq_right hj

theorem inside (hn : n ≤ N) (x y : Word A N) :
    project (box_subset hn) (swap n x y) = project (box_subset hn) x :=
  funext fun i => ite_eq_left i.property

variable [MeasurableSpace A] {q : Letters A}

theorem splice_pair (hn : n ≤ N) (hS : S ⊆ box N) (hs : box n \ box w ⊆ S)
    (he : project hS x = project hS y) :
    Carrier.splice q (box_subset hn) (box w) (swap n x y) *
      Carrier.splice q (box_subset hn) (box w) (swap n y x) =
    Carrier.splice q (box_subset hn) (box w) x * Carrier.splice q (box_subset hn) (box w) y := by
  simp only [Carrier.splice,outside hS hs he,outside hS hs he.symm]
  rw [inside hn x y,inside hn y x]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar
end
