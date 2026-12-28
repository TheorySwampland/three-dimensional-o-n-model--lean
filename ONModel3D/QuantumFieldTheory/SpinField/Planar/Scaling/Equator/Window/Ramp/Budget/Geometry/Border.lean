module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Remove a layer along the faces of each half-open block. Packing
full blocks gives a bound uniform in the position and shape of the set
being trimmed, even when pinned rectangles cross the belt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry

open Finset StatisticalMechanics
open NonGaussian.Encounter (cube mem_cube cube_card)

variable {c x y : Site} {U : Finset Site} {R t w : ℕ}

def inner (t w : ℕ) (z : Site) :=
  cube (fun i => corner t z i + w) (t - 2*w)

def border (t w : ℕ) (z : Site) := cube (corner t z) t \ inner t w z

theorem inner_subset (t w : ℕ) (z : Site) :
    inner t w z ⊆ cube (corner t z) t := by
  intro x hx
  refine mem_cube.mpr fun i => ?_
  have := mem_cube.mp hx i
  omega

theorem border_card (t w : ℕ) (z : Site) :
    (border t w z).card ≤ 6 * w * t^2 := by
  rw [border,card_sdiff_of_subset (inner_subset t w z),cube_card,inner,cube_card]
  by_cases h : 2*w ≤ t
  · rw [Nat.sub_le_iff_le_add]
    let x := t - 2*w
    have he : t = x + 2*w := (Nat.sub_add_cancel h).symm
    change t^3 ≤ 6*w*t^2 + x^3
    rw [he]
    nlinarith [Nat.zero_le (w^2*x),Nat.zero_le (w^3)]
  exact (Nat.sub_le _ _).trans (by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega))

/-- Every site outside the removed layer keeps its entire w-box
in a single grid cell. -/
theorem stable (ht : 0 < t) (hx : x ∉ border t w (cell t x))
    (hy : y ∈ move x (box w)) : cell t y = cell t x := by
  have hi : x ∈ inner t w (cell t x) := by
    by_contra h
    exact hx (mem_sdiff.mpr ⟨(cell_iff ht).mp rfl,h⟩)
  refine (cell_iff ht).mpr (mem_cube.mpr fun i => ?_)
  have hh := mem_cube.mp hi i
  have hd := (dist_pi_le_iff (Nat.cast_nonneg _)).mp (Bridge.in_cube.mp hy) i
  rw [Int.dist_eq] at hd
  have he := abs_le.mp (show |y i - x i| ≤ (w:ℤ) by exact_mod_cast hd)
  omega

def strip (U : Finset Site) (t w : ℕ) :=
  (U.image (cell t)).biUnion (border t w)

theorem strip_card (ht : 0 < t) (ht' : t ≤ R)
    (hu : U ⊆ move c (box (2*R))) (w : ℕ) :
    (strip U t w).card * t ≤ 2058 * w * R^3 := by
  have h : (U.image (cell t)).card * t^3 ≤ 343 * R^3 := by
    simpa only [blocks,Nat.mul_one] using pack ht (show 0 < (1:ℕ) by decide)
      (by simpa only [Nat.mul_one] using ht') hu
  have h' : (strip U t w).card ≤ (U.image (cell t)).card * (6*w*t^2) :=
    card_biUnion_le_card_mul _ _ _ (fun i _ => border_card t w i)
  calc
    _ ≤ (U.image (cell t)).card * (6*w*t^2) * t := Nat.mul_le_mul_right _ h'
    _ = 6*w * ((U.image (cell t)).card * t^3) := by ring
    _ ≤ 6*w * (343 * R^3) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem stable_of_clear (ht : 0 < t) (hx : x ∈ U) (he : x ∉ strip U t w)
    (hy : y ∈ move x (box w)) : cell t y = cell t x :=
  stable ht (fun h => he (mem_biUnion.mpr ⟨_,mem_image_of_mem (cell t) hx,h⟩)) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry
end
