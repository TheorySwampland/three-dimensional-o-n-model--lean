module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single deterministic allowed set for all positive levels.
A hit on an allowed small cell certifies clearance from every wall for
the whole box around its trial center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry

open Finset StatisticalMechanics

variable {r R k : ℕ} {N σ x : ℝ} {U B : Finset Site} {F : Finset ℝ} {c : Site}

def allowed (U : Finset Site) (r : ℕ) (N σ : ℝ) (F : Finset ℝ) :=
  U \ F.biUnion fun x => strip U (period r N x) (exclusion r N σ x)

theorem allowed_subset : allowed U r N σ F ⊆ U := sdiff_subset

theorem allowed_loss (hr : 0 < r) (hn : 1 ≤ N) (hR : (r:ℝ) * N ≤ R)
    (hs : 0 ≤ σ) (hf : ∀ x ∈ F, x ∈ Set.Icc σ 1)
    (hu : U ⊆ move c (box (2*R))) (h : 16464 * (F.card:ℝ) ≤ N^(σ/2)) :
    ((U \ allowed U r N σ F).card : ℝ) ≤ R^3 * N^(-(σ/2)) := by
  have he : U \ allowed U r N σ F ⊆
      F.biUnion fun x => strip U (period r N x) (exclusion r N σ x) :=
    fun i hi => by
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      exact by_contra fun e => hn (mem_sdiff.mpr ⟨hi,e⟩)
  have hp := zero_lt_one.trans_le hn
  refine (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun i hi =>
    wall_bound hr hn hR hs (hf i hi).1 (hf i hi).2 hu)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  calc
    _ = (16464 * F.card : ℝ) * ((R:ℝ)^3 * N^(-σ)) := by ring
    _ ≤ N^(σ/2) * ((R:ℝ)^3 * N^(-σ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [mul_left_comm,← Real.rpow_add hp,show σ/2 + -σ = -(σ/2) by ring]

theorem kept_clear (hr : 0 < r) (hn : 1 ≤ N) (hx : σ ≤ x) (hF : x ∈ F)
    (ω : Sample k B) {i : ↥B} (hi : i ∈ kept r (allowed U r N σ F) ω)
    {y : Site} (hy : dist y (location r ω i) ≤ 2 * ((r:ℝ) * N^(x-σ))) :
    cell (period r N x) y = cell (period r N x) (location r ω i) := by
  obtain ⟨z,hz,he⟩ := mem_image.mp (mem_filter.mp hi).2
  obtain ⟨hz,hb⟩ := mem_sdiff.mp hz
  have ho : z ∉ strip U (period r N x) (exclusion r N σ x) :=
    fun h => hb (mem_biUnion.mpr ⟨x,hF,h⟩)
  have hd := cell_dist hr ((location_cell hr ω i).trans he.symm)
  have ht := (exclusion_bounds hr hn hx).1
  have hyz : dist y z ≤ exclusion r N σ x := by
    refine (dist_triangle y (location r ω i) z).trans ?_
    linarith only [hd,ht,hy]
  have hoz := hd.trans (le_trans (le_add_of_nonneg_right (dist_nonneg.trans hy)) ht)
  exact (stable_of_clear (period_pos hr N x) hz ho (Bridge.in_cube.mpr hyz)).trans
    (stable_of_clear (period_pos hr N x) hz ho (Bridge.in_cube.mpr hoz)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry
end
