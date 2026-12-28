module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Cell
public import ONModel3D.StatisticalMechanics.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! The projection in temperature/unit.md uses the open Euclidean ball.
The lattice cube is used only as a finite enumeration of its sites.
The two endpoint walls have an entire lattice step of clearance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Height (point)

/-- Unscaled Euclidean ball centered at the origin. -/
def ball (r : ℝ) : Finset Site := (box ⌈r⌉₊).filter fun x => ‖point x‖ < r

/-- The transverse endpoint of the parallel pair of heat bonds. -/
def endSite (n : ℕ) : Site := Pi.single 1 (n : ℤ)

variable {r s : ℝ} {x : Site}

theorem mem_ball : x ∈ ball r ↔ ‖point x‖ < r := by
  rw [ball, Finset.mem_filter, and_iff_right_of_imp]
  intro hx
  refine (Pressure.box_mem_iff _ _).mpr fun i => ?_
  have hi : |(x i : ℝ)| ≤ (⌈r⌉₊ : ℝ) :=
    (NonGaussian.Height.Wave.abs_coord_le (point x) i).trans (hx.le.trans (Nat.le_ceil r))
  exact_mod_cast abs_le.mp hi

theorem ball_mono : Monotone ball :=
  fun _ _ h _ hx => mem_ball.mpr ((mem_ball.mp hx).trans_le h)

theorem step_mem_ball (hr : 1 < r) (i : Fin 3) : Pi.single i 1 ∈ ball r := by
  have he : ‖point (Pi.single i 1)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [point, Pi.single_apply]
  exact mem_ball.mpr (lt_of_le_of_lt (le_of_sq_le_sq (by simpa using he.le) zero_le_one) hr)

theorem zero_mem_ball (hr : 0 < r) : 0 ∈ ball r := by
  have he : point 0 = 0 := by ext; simp [point]
  rwa [mem_ball, he, norm_zero]

theorem box_subset_ball {n : ℕ} (hn : 2 * (n : ℝ) < r) : box n ⊆ ball r := by
  intro z hz
  refine mem_ball.mpr (lt_of_le_of_lt
    (NonGaussian.Height.Wave.norm_le_of_coord (Nat.cast_nonneg n) ?_) hn)
  intro i
  change |(z i : ℝ)| ≤ (n : ℝ)
  exact_mod_cast abs_le.mpr ((Pressure.box_mem_iff z n).mp hz i)

/-- Sufficient clearance for both conditional replacements. -/
theorem disjoint_end (hr : 0 < r) {n : ℕ} (hn : 2*r + 3 < (n : ℝ)) :
    Disjoint (neighborhood (ball r)) (move (endSite n) (ball r)) := by
  have hb : ball r ⊆ box ⌈r⌉₊ := Finset.filter_subset _ _
  have hh : neighborhood (ball r) ⊆ box (⌈r⌉₊ + 1) := by
    refine Finset.Subset.trans ?_ (Critical.Activation.neighborhood_box ⌈r⌉₊)
    exact Finset.union_subset_union hb (Finset.union_subset_union
      (Finset.image_mono _ (incident_mono hb)) (Finset.image_mono _ (incident_mono hb)))
  have hsize : 2 * ⌈r⌉₊ + 1 < n := by
    have hceil := Nat.ceil_lt_add_one hr.le
    exact_mod_cast (by linarith only [hn,hceil] : 2 * (⌈r⌉₊ : ℝ) + 1 < n)
  apply Finset.disjoint_left.mpr
  intro y hy hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
  have hi := ((Pressure.box_mem_iff _ _).mp (hh hy) 1).2
  change (endSite n + w) 1 ≤ _ at hi
  rw [Pi.add_apply, endSite, Pi.single_eq_same] at hi
  have hj := ((Pressure.box_mem_iff _ _).mp (hb hw) 1).1
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
