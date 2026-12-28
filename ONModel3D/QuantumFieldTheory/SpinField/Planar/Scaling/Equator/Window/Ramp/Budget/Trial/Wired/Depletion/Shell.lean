module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Face.Cover
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Face.Cover

/-! Shrink the exterior to the covered belt by removing only loops
of the contracted graph. Subadditivity then splits the first harmonic
over a fixed number of patches, retaining the actual couplings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open Thermal.Ring.Face (Index)
open Thermal.Ring.Patch (τ split_one)
open Thermal.Length.Weak (left mem_left)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Thermal.Exclusion.Wall.Response.Vector.Face (shrink)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge.Chain.Signed (environment)
open Critical

variable {s d N t : ℕ}

theorem shell (ht : 1 ≤ t) (hd : 39*t ≤ d) (hu : d ≤ 40*t) (hs : s < d)
    (q : ↥(box N) → ℝ) :
    let g := environment (freeGraph betaChi_pos.le (box N)) q
    τ g (outside d N) (left s N) ≤ ∑ j : Index 40, τ g (piece N d t j) (left s N) := by
  intro g
  have he : Disjoint (left s N) (outside d N) :=
    disjoint_left.mpr fun x hx ho => outside_iff.mp ho
      (Cut.box_subset (by omega : s ≤ d-1) (mem_left.mp hx))
  have h₁ : Disjoint (left s N) (band N d t) := he.mono_right band_sub
  have h₂ : τ g (outside d N) (left s N) ≤ τ g (band N d t) (left s N) := by
    refine shrink g band_sub ?_ ?_
    · intro e hm hn
      have hy := not_not.mp (mt outside_iff.mpr hn)
      have hx := (Pressure.step_mem_box_succ hy e.val.2).2
      change target e.val - Pi.single e.val.2 1 ∈ box (d-1+1) at hx
      rw [target,add_sub_cancel_right,show d-1+1 = d by omega] at hx
      exact covered ht hd hu _ hm hx
    intro e hm hn
    have hy := not_not.mp (mt outside_iff.mpr hn)
    have hx := (Pressure.step_mem_box_succ hy e.val.2).1
    rw [show d-1+1 = d by omega] at hx
    exact covered ht hd hu _ hm hx
  rw [← mode_one g (band N d t),mode_swap g h₁.symm,mode_one] at h₂
  refine h₂.trans ((split_one g (left s N) (band N d t) (piece N d t)
    (fun i _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩) ?_).trans ?_)
  · intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact ⟨j,hj⟩
  refine sum_le_sum fun i _ => le_of_eq ?_
  rw [← mode_one,mode_swap g (he.mono_right (subset i)),mode_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion
