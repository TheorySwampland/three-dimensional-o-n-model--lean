module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Thin
import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A rigid motion from the last axis to a line segment

Every segment is the image of a piece of the last axis. Neighbourhoods of the
segment are carried back into thin tubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ

open QFTInfra.Foundation Matrix

variable {R h : ℝ} {p q : Point 2}

/-- A segment on the last axis is moved onto a given segment. -/
theorem exists_frame (p q : Point 2) : ∃ (g : Move) (l : ℝ), 0 ≤ l ∧
    ∀ t : ℝ, g.point ![0, 0, t * l] = p + t • (q - p) := by
  by_cases hv : q - p = 0
  · refine ⟨shift p, 0, le_rfl, fun t => ?_⟩
    rw [shift_point, hv, smul_zero, mul_zero, add_zero]
    ext k
    fin_cases k <;> simp
  have hu : Ising3D.QuantumFieldTheory.radius (![0, 0, 1] : Point 2) = 1 := by
    simp [Ising3D.QuantumFieldTheory.radius, Fin.sum_univ_three]
  obtain ⟨Q, hQ, hd⟩ := UniqueCFT.exists_orthogonal_direction hu hv
  refine ⟨⟨Q, hQ, p⟩, Ising3D.QuantumFieldTheory.radius (q - p), Real.sqrt_nonneg _, fun t => ?_⟩
  have he : (![0, 0, t * Ising3D.QuantumFieldTheory.radius (q - p)] : Point 2) =
      (t * Ising3D.QuantumFieldTheory.radius (q - p)) • ![0, 0, 1] := by
    ext k
    fin_cases k <;> simp
  change Q *ᵥ _ + p = _
  rw [he, mulVec_smul, mul_smul, hd, add_comm]

private theorem coordinate_le (g : Move) (x y : Point 2) (j : Fin 3) :
    |x j - y j| ≤ 2 * dist (g.point x) (g.point y) := by
  let v := x - y
  let δ := dist (g.point x) (g.point y)
  have hδ : 0 ≤ δ := dist_nonneg
  have he : g.point x - g.point y = g.matrix *ᵥ v := by
    unfold Move.point v
    rw [add_sub_add_right_eq_sub, mulVec_sub]
  have hdot : (g.matrix *ᵥ v) ⬝ᵥ (g.matrix *ᵥ v) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec, vecMul_mulVec, g.orthogonal, vecMul_one]
  have hk (k : Fin 3) : |(g.matrix *ᵥ v) k| ≤ δ := by
    rw [← he, Pi.sub_apply, ← Real.dist_eq]
    exact dist_le_pi_dist _ _ k
  have hs (k : Fin 3) := sq_le_sq' (abs_le.mp (hk k)).1 (abs_le.mp (hk k)).2
  have hj : v j ^ 2 ≤ v ⬝ᵥ v := by
    simp only [dotProduct, ← sq]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)
  rw [← hdot] at hj
  simp only [dotProduct, Fin.sum_univ_three, ← sq] at hj
  change |v j| ≤ 2 * δ
  exact abs_le_of_sq_le_sq (by linarith only [hj, hs 0, hs 1, hs 2, sq_nonneg δ])
    (by positivity)

/-- A thin neighbourhood of the segment comes from a thin tube. -/
theorem frame_tube {g : Move} {l : ℝ} (hl : 0 ≤ l)
    (hg : ∀ t : ℝ, g.point ![0, 0, t * l] = p + t • (q - p)) (hh : 0 < h) :
    ∃ r, 0 < r ∧ ∀ x, g.point x ∈ Metric.thickening r (segment ℝ p q) → x ∈ tube (l + 1) h := by
  refine ⟨min h 1 / 2, by positivity, fun x hx => ?_⟩
  obtain ⟨y, hy, hd⟩ := Metric.mem_thickening_iff.mp hx
  rw [segment_eq_image'] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  dsimp only at hd
  rw [← hg t] at hd
  have hb (j : Fin 3) := (coordinate_le g x ![0, 0, t * l] j).trans_lt
    ((mul_lt_mul_of_pos_left hd two_pos).trans_eq (mul_div_cancel₀ _ two_ne_zero))
  have h₀ : |x 0 - 0| < min h 1 := hb 0
  have h₁ : |x 1 - 0| < min h 1 := hb 1
  have h₂ : |x 2 - t * l| < min h 1 := hb 2
  rw [sub_zero] at h₀ h₁
  refine ⟨h₀.trans_le (min_le_left _ _), h₁.trans_le (min_le_left _ _), ?_⟩
  have h₃ := abs_lt.mp (h₂.trans_le (min_le_right _ _))
  have h₄ := mul_le_mul_of_nonneg_right ht.2 hl
  have h₅ := mul_nonneg ht.1 hl
  exact abs_lt.mpr ⟨by linarith only [h₃.1, h₅, hl], by linarith only [h₃.2, h₄]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ
end
