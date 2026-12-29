module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-! One cut separates a small source from an arbitrarily
distant wall. Its price is the product of the two pinning costs
with the actual supports on each side of the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Classical Topology
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg gibbsAverage)
open Stress.Fixed.Construction (cubeWall freeCube prediction_wall)
open Stress.Fixed.Construction.WallGate
open NonGaussian (betaChi)
open Critical (mem_box_norm)
open Critical.Cut (box_subset)

variable {r m R k : ℕ} {σ C K d M ε : ℝ} {F G H : Observable}

def cut (m R : ℕ) : Bool → Finset Site :=
  fun b => if b then box (4*m) else box (4*R) \ box (4*m)

def endpoints (r R : ℕ) : Bool → Finset Site :=
  fun b => if b then box r else cubeWall R

def seam (m : ℕ) : Bool → Finset Site :=
  fun b => if b then cubeWall (4*m) else cubeWall (4*m+1)

theorem annulus (hr : 0 < r) (hm : r ≤ m) (hR : 8*m < R) :
    Family (box (4*R)) (cut m R) (endpoints r R) (seam m) := by
  have hd : Disjoint (box (4*m)) (box (4*R) \ box (4*m)) :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi
  constructor
  · rintro (_ | _)
    · exact Finset.sdiff_subset
    · exact box_subset (by omega)
  · intro i j h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact hd.symm
    · exact hd
    · exact (h rfl).elim
  · rintro (_ | _)
    · exact Finset.sdiff_subset_sdiff (box_subset (by omega)) (box_subset (by omega))
    · exact box_subset (by omega)
  · rintro (_ | _)
    · change cubeWall (4*m+1) ⊆ box (4*R) \ box (4*m)
      rw [cubeWall,Nat.add_sub_cancel]
      exact Finset.sdiff_subset_sdiff (box_subset (by omega)) (Finset.Subset.refl _)
    · exact Finset.sdiff_subset
  · rintro (_ | _)
    · exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
        (Finset.mem_sdiff.mp h₁).2 (box_subset (by omega) (Finset.mem_sdiff.mp h₂).1)
    · exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
        (Finset.mem_sdiff.mp h₂).2 (box_subset (by omega) h₁)
  · rintro (_ | _)
    · exact outside_inside _ _
    · exact Finset.inter_subset_left.trans (cube_inside (by omega))

def Dominated (r m R : ℕ) (d : ℝ) : Prop :=
  ∀ F H : Observable, IsBoundedObservable F → DependsOn F (box r : Set Site) →
    IsBoundedObservable H → DependsOn H (cubeWall R : Set Site) →
    (∫ ω, |F ω| * |H ω| ∂(freeCube R).toMeasure) ≤
      d * (∫ ω, |F ω| ∂(freeCube m).toMeasure) * ∫ ω, |H ω| ∂(outside m R).toMeasure

theorem dominate (hr : 0 < r) (hm : r ≤ m) (hR : 8*m < R) (hd : 0 < d)
    (hc : ∀ b, Cost betaChi (cut m R b) (endpoints r R b) (seam m b) d) :
    Dominated r m R (d*d) := by
  intro F H hf hs hh he
  let X (b : Bool) := if b then F else H
  have hx (b : Bool) : IsBoundedObservable (X b) := by
    cases b
    · exact hh
    · exact hf
  have hl (b : Bool) : DependsOn (X b) (endpoints r R b : Set Site) := by
    cases b
    · exact he
    · exact hs
  have h := (annulus hr hm hR).bounded_estimate NonGaussian.Threshold.betaChi_pos.le
    ⟨0,origin_mem _⟩ (fun _ => hd) hc hx hl
  rw [mul_assoc (d*d)]
  simp only [Fintype.prod_bool] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
