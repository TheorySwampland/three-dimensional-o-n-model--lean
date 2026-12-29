module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Island.Shell
import Mathlib.Tactic.Linarith

/-! # Two collars of the first set

The level function is the planar distance from the entire first region,
including all of its components. Measuring the unread sites in a level
interval leaves a gap of the same width despite the old record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Separate

open UniqueCFT.Entropy
open Plane (layer)
open Arm.Opening.Guard (depth depth_le depth_lipschitz)
open scoped Classical

variable {A Y : Finset Sweep.Site} {x : Sweep.Site} {n : ℕ} {l : ℝ}

/-- Distance to the tested sites in the plane. -/
def radius (A : Finset Sweep.Site) (x : Sweep.Site) : ℝ := depth A (x 0) (x 1)

theorem radius_zero (hx : x ∈ A) : radius A x = 0 := by
  exact le_antisymm ((depth_le hx).trans_eq (by simp)) (Arm.Opening.Guard.depth_nonneg _ _ _)

theorem radius_step (A : Finset Sweep.Site) (x y : Sweep.Site) :
    radius A x - radius A y ≤ |(x 0 : ℝ) - y 0| + |(x 1 : ℝ) - y 1| :=
  (abs_le.mp (depth_lipschitz A (x 0) (x 1) (y 0) (y 1))).2

/-- An interval of distances to A with the old record removed. -/
def band (n : ℕ) (Y A : Finset Sweep.Site) (I : Set ℝ) : Finset Sweep.Site :=
  (layer n \ Y).filter fun i => radius A i ∈ I

theorem mem_band {I : Set ℝ} :
    x ∈ band n Y A I ↔ x ∈ layer n \ Y ∧ radius A x ∈ I := by simp [band]

theorem band_sub {I : Set ℝ} : band n Y A I ⊆ layer n \ Y := fun _ h => (mem_band.mp h).1

theorem band_away {I J : Set ℝ} (hd : Disjoint I J) : Disjoint (band n Y A I) (band n Y A J) :=
  Finset.disjoint_left.mpr fun _ h h' =>
    Set.disjoint_left.mp hd (mem_band.mp h).2 (mem_band.mp h').2

theorem band_record {I : Set ℝ} : Disjoint Y (band n Y A I) :=
  (Finset.subset_sdiff.mp band_sub).2.symm

theorem band_fill (r : ℝ)
    {i : Sweep.Site} (hi : i ∈ layer n) (x : Sweep.Site)
    (hx : x ∈ band n Y A (Set.Iic r))
    (hd : |(i 0 : ℝ) - x 0| + |(i 1 : ℝ) - x 1| ≤ 32*l) :
    i ∈ Y ∪ band n Y A (Set.Ioc r (r+32*l)) ∪ band n Y A (Set.Iic r) := by
  by_cases hy : i ∈ Y
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
  have hi' := Finset.mem_sdiff.mpr ⟨hi,hy⟩
  rcases le_or_gt (radius A i) r with h₁ | h₁
  · exact Finset.mem_union_right _ (mem_band.mpr ⟨hi',h₁⟩)
  have hh : radius A x ≤ r := (mem_band.mp hx).2
  have h₂ : radius A i ≤ r+32*l := by linarith only [hh, hd, radius_step A i x]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_band.mpr ⟨hi',h₁,h₂⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Separate
end
