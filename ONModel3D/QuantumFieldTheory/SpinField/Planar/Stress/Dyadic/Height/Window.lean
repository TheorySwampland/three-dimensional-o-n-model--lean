module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! # Exact support and coverage of the single-layer design

A centered grid cell lies in the plateau of the bump at its center.
The finite sum used by the readings is the entire sum over lattice sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height

open MeasureTheory QFTInfra.Foundation StatisticalMechanics
open Root (embed nearest phase offsetLaw)

open Critical (mem_box_norm)

theorem amplitude_pos : 0 < amplitude := by
  have hn : (box 5).Nonempty := ⟨0, mem_box_norm.mpr (by simp)⟩
  exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hn))

theorem embed_norm (i : Site) : ‖embed i‖ = ‖i‖ := by
  have he (j) : ‖embed i j‖ = ‖i j‖ := by
    change ‖(i j : ℝ)‖ = ‖i j‖
    simp [Int.norm_eq_abs]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    exact (he j).le.trans (norm_le_pi_norm i j)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    exact (he j).ge.trans (norm_le_pi_norm (embed i) j)

theorem phase_bound (x : Point 2) : ‖phase x‖ ≤ 1/2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : 0 ≤ (1 : ℝ) / 2)).mpr fun k => ?_
  have h := Root.mem_cell.mp (Root.phase_mem x) k
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [h.1],h.2.le⟩

theorem window_radius (x : Point 2) : window x = bump (radius x ^ 2) := by
  simp only [window, radius, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem window_one {x : Point 2} (hx : radius x ≤ 1) : window x = 1 := by
  rw [window_radius]
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (Real.sqrt_nonneg _) hx

theorem window_zero {x : Point 2} (hx : 4 ≤ radius x) : window x = 0 := by
  rw [window_radius]
  apply bump.zero_of_le_dist
  rw [dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
  change (16 : ℝ) ≤ _
  nlinarith

theorem plateau (x : Point 2) : window (x - embed (nearest x)) = 1 := by
  have hr : radius (phase x) ≤ 2 * ‖phase x‖ := Scaling.Collision.Ring.radius_le_two_norm _
  exact window_one (hr.trans (by linarith [phase_bound x]))

theorem term_support (x : Point 2) (j : Site) (h : window (phase x - embed j) ≠ 0) :
    j ∈ box 5 := by
  have h₁ : ‖phase x - embed j‖ < 4 :=
    lt_of_le_of_lt (Scaling.Collision.norm_le_radius _) (lt_of_not_ge (h ∘ window_zero))
  apply mem_box_norm.mpr
  have h₂ := norm_sub_le (phase x) (phase x - embed j)
  rw [sub_sub_cancel, embed_norm] at h₂
  norm_num
  linarith [phase_bound x]

theorem value_eq_sum (b : Table) (x : Point 2) :
    value b x = 1 + amplitude * ∑' j : Site, (b j).val * window (x - embed j) := by
  have he := (Equiv.addLeft (nearest x)).tsum_eq
    (fun j => (b j).val * window (x - embed j))
  rw [← he]
  simp only [Equiv.coe_addLeft, map_add, ← sub_sub]
  unfold value
  congr 2
  exact (tsum_eq_sum (s := box 5) fun j hj => mul_eq_zero_of_right _ (by
    by_contra h
    exact hj (term_support _ _ h))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height
end
