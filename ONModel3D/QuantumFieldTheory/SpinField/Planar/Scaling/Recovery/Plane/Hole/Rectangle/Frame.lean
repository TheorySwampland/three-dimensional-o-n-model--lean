module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Sector
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Each buffered piece lies in a fixed physical frame, and distinct
pieces retain the sum of their two inset widths as a gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Rectangle

open Filter UniqueCFT.Entropy
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane (place)

variable {r t : ℕ → ℝ} {u v : ℂ} {δ M w : ℝ} {i n : ℕ}

private theorem coord_abs_le (z : ℂ) (d : Fin 2) : |coord z d| ≤ ‖z‖ := by
  fin_cases d
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

/-- The buffered patch belongs to the bounded physical frame at every
row of the volume and digit mesh. -/
theorem framed (V : Ultrafilter Light.Index) (hr : ∀ i, r i = Real.exp (t i))
    (hw : 0 ≤ w) (j : Side) :
    Light.Plane.Framed V t (Layer.patch (hole r u v δ M w j) (collar r u v δ M w j)) := by
  let a := lower u v δ M j
  let b := upper u v δ M j
  let C := 1 + ‖a‖ + ‖b‖
  have hC : 0 < C := by
    dsimp [C]
    linarith only [norm_nonneg a, norm_nonneg b]
  have hw' : 0 ≤ 2 * w / 3 := by linarith only [hw]
  refine ⟨C, hC, .of_forall fun p x hx d => ?_⟩
  have hp : 0 < r p.1 := by rw [hr]; exact Real.exp_pos _
  change x ∈ hole r u v δ M w j p.1 ∪ collar r u v δ M w j p.1 at hx
  rw [hole_union_collar hp hw] at hx
  obtain ⟨hl, hu⟩ := (mem_buffer hp).mp hx d
  change coord a d + 2 * w / 3 ≤ (x d : ℝ) / r p.1 at hl
  change (x d : ℝ) / r p.1 ≤ coord b d - 2 * w / 3 at hu
  have hl' := (neg_le_abs (coord a d)).trans (coord_abs_le a d)
  have hu' := (le_abs_self (coord b d)).trans (coord_abs_le b d)
  have habs : |(x d : ℝ) / r p.1| ≤ C := by
    rw [abs_le]
    dsimp [C]
    constructor <;> linarith only [hl, hu, hl', hu', hw', norm_nonneg a, norm_nonneg b]
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, hr p.1] at habs
  exact habs

private theorem ordered_endpoints (hord : ∀ d, coord u d ≤ coord v d) (hδ : 0 ≤ δ)
    {j k : Side} (hjk : j ≠ k) :
    ∃ d : Fin 2, coord (upper u v δ M j) d ≤ coord (lower u v δ M k) d ∨
      coord (upper u v δ M k) d ≤ coord (lower u v δ M j) d := by
  have hre : u.re ≤ v.re := hord 0
  have him : u.im ≤ v.im := hord 1
  cases j <;> cases k <;> try contradiction
  all_goals
    first
    | refine ⟨1, Or.inl ?_⟩
      dsimp [upper, lower, coord]
      linarith only [him, hδ]
    | refine ⟨1, Or.inr ?_⟩
      dsimp [upper, lower, coord]
      linarith only [him, hδ]
    | refine ⟨0, Or.inl ?_⟩
      dsimp [upper, lower, coord]
      linarith only [hre, hδ]
    | refine ⟨0, Or.inr ?_⟩
      dsimp [upper, lower, coord]
      linarith only [hre, hδ]

/-- The two buffers each retreat by (2w/3) from an ordering
coordinate, giving the full sum of these retreats in lattice distance. -/
theorem buffer_distance (hr : 0 < r i) (hord : ∀ d, coord u d ≤ coord v d) (hδ : 0 ≤ δ)
    {j k : Side} (hjk : j ≠ k) {x y : Sweep.Site}
    (hx : x ∈ buffer r u v δ M w j i) (hy : y ∈ buffer r u v δ M w k i) :
    (4 * w / 3) * r i ≤ ‖place x - place y‖ := by
  obtain ⟨d, hd⟩ := ordered_endpoints (M := M) hord hδ hjk
  obtain ⟨hxl, hxu⟩ := (mem_buffer hr).mp hx d
  obtain ⟨hyl, hyu⟩ := (mem_buffer hr).mp hy d
  have hgap : 4 * w / 3 ≤ |(x d : ℝ) / r i - (y d : ℝ) / r i| := by
    rcases hd with hd | hd
    · exact (show 4 * w / 3 ≤ -((x d : ℝ) / r i - (y d : ℝ) / r i) by
        linarith only [hd, hxu, hyl]).trans (neg_le_abs _)
    · exact (show 4 * w / 3 ≤ (x d : ℝ) / r i - (y d : ℝ) / r i by
        linarith only [hd, hxl, hyu]).trans (le_abs_self _)
  exact (mul_le_mul_of_nonneg_right hgap hr.le).trans (coord_dist hr x y d)

theorem patch_distance (hr : 0 < r i) (hord : ∀ d, coord u d ≤ coord v d)
    (hδ : 0 ≤ δ) (hw : 0 ≤ w) {j k : Side} (hjk : j ≠ k) {x y : Sweep.Site}
    (hx : x ∈ Layer.patch (hole r u v δ M w j) (collar r u v δ M w j) i n)
    (hy : y ∈ Layer.patch (hole r u v δ M w k) (collar r u v δ M w k) i n) :
    (4 * w / 3) * r i ≤ ‖place x - place y‖ := by
  simp only [Layer.patch, hole_union_collar hr hw] at hx hy
  exact buffer_distance hr hord hδ hjk hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Rectangle
end
