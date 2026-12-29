module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Space
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Closed physical rectangles sampled on the actual plane grid,
with exact endpoint tests and collar distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Rectangle

open Finset UniqueCFT.Entropy
open Scaling.Equator.Plane (place)
open Scaling.Equator.Prior.Square (coordinate_norm)

def coord (z : ℂ) (j : Fin 2) : ℝ := ![z.re,z.im] j

@[simp] theorem coord_zero (z : ℂ) : coord z 0 = z.re := rfl
@[simp] theorem coord_one (z : ℂ) : coord z 1 = z.im := rfl

def point (r : ℝ) (x : Sweep.Site) : ℂ := ⟨(x 0 : ℝ) / r, (x 1 : ℝ) / r⟩

theorem coord_point (r : ℝ) (x : Sweep.Site) (j : Fin 2) :
    coord (point r x) j = (x j : ℝ) / r := by
  fin_cases j <;> rfl

def shift (z : ℂ) (d : ℝ) : ℂ := ⟨z.re + d, z.im + d⟩

theorem coord_shift (z : ℂ) (d : ℝ) (j : Fin 2) :
    coord (shift z d) j = coord z j + d := by
  fin_cases j <;> rfl

def inset (r : ℝ) (a b : ℂ) (d : ℝ) : Finset Sweep.Site :=
  Fintype.piFinset fun j => Icc ⌈(coord a j + d) * r⌉ ⌊(coord b j - d) * r⌋

theorem mem_inset {r : ℝ} (hr : 0 < r) {a b : ℂ} {d : ℝ} {x : Sweep.Site} :
    x ∈ inset r a b d ↔
      ∀ j, coord a j + d ≤ (x j : ℝ) / r ∧ (x j : ℝ) / r ≤ coord b j - d := by
  rw [inset, Fintype.mem_piFinset]
  simp only [mem_Icc, Int.ceil_le, Int.le_floor, le_div_iff₀ hr, div_le_iff₀ hr]

theorem mem_rectangle_coord {a b z : ℂ} :
    z ∈ Local.rectangle a b ↔ ∀ j, coord a j ≤ coord z j ∧ coord z j ≤ coord b j := by
  constructor
  · intro h j
    fin_cases j
    · exact h.1
    · exact h.2
  · intro h
    exact ⟨h 0, h 1⟩

theorem mem_inset_rectangle {r : ℝ} (hr : 0 < r) {a b : ℂ} {d : ℝ} {x : Sweep.Site} :
    x ∈ inset r a b d ↔ point r x ∈ Local.rectangle (shift a d) (shift b (-d)) := by
  rw [mem_inset hr, mem_rectangle_coord]
  simp only [coord_shift, coord_point, sub_eq_add_neg]

theorem inset_anti {r : ℝ} (hr : 0 < r) (a b : ℂ) {d e : ℝ} (h : d ≤ e) :
    inset r a b e ⊆ inset r a b d := by
  intro x hx
  refine (mem_inset hr).mpr fun j => ?_
  obtain ⟨hl, hu⟩ := (mem_inset hr).mp hx j
  constructor <;> linarith only [h, hl, hu]

theorem norm_le_of_coord {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) {x : Sweep.Site}
    (hx : ∀ j, |(x j : ℝ) / r| ≤ M) : ‖place x‖ ≤ M * r := by
  have h (j : Fin 2) : |(x j : ℝ)| ≤ M * r := by
    simpa only [abs_div, abs_of_pos hr, div_le_iff₀ hr] using hx j
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hM hr.le)).mpr fun j => ?_
  rw [Int.norm_eq_abs]
  fin_cases j
  · change |(place x 0 : ℝ)| ≤ M * r
    simpa only [place, Matrix.cons_val_zero, Int.cast_zero, abs_zero] using mul_nonneg hM hr.le
  · exact h 0
  · exact h 1

theorem coord_dist {r : ℝ} (hr : 0 < r) (y x : Sweep.Site) (j : Fin 2) :
    |(y j : ℝ) / r - (x j : ℝ) / r| * r ≤ ‖place y - place x‖ := by
  have hp (a : Sweep.Site) : place a j.succ = a j := by
    fin_cases j <;> rfl
  have h := coordinate_norm (place y - place x) j.succ
  rw [Pi.sub_apply, Int.cast_sub, hp y, hp x] at h
  rw [← sub_div, abs_div, abs_of_pos hr, div_mul_cancel₀ _ hr.ne']
  exact h

/-- Leaving the wider rectangle costs at least the difference
of the two inset widths in physical distance. -/
theorem dist_inset {r : ℝ} (hr : 0 < r) {a b : ℂ} {d e : ℝ} {x y : Sweep.Site}
    (hy : y ∈ inset r a b d) (hx : x ∉ inset r a b e) :
    (d - e) * r ≤ ‖place y - place x‖ := by
  obtain ⟨j, hj⟩ := not_forall.mp (fun h => hx ((mem_inset hr).mpr h))
  obtain ⟨hyl, hyu⟩ := (mem_inset hr).mp hy j
  have h : d - e ≤ |(y j : ℝ) / r - (x j : ℝ) / r| := by
    rcases not_and_or.mp hj with hl | hu
    · exact (show d - e ≤ (y j : ℝ) / r - (x j : ℝ) / r by
        linarith only [lt_of_not_ge hl,hyl]).trans (le_abs_self _)
    · exact (show d - e ≤ -((y j : ℝ) / r - (x j : ℝ) / r) by
        linarith only [lt_of_not_ge hu,hyu]).trans (neg_le_abs _)
  exact (mul_le_mul_of_nonneg_right h hr.le).trans (coord_dist hr y x j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Rectangle
end
