module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Primitive

/-! Bounds on the ordered rows for an affine deformation.
All motion probes are evaluated about the origin, including a
translation at a point away from the chosen root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Matrix

variable {R : ℝ} {x y : Point 2}

private theorem gauge_affine (p : Part) (hx : ‖x‖ ≤ R) :
    Gauge 0 R 3 (affineJet (polarization p) x) := by
  have ha : ∀ i j, |polarization p i j| ≤ 1 := by
    intro i j
    cases p <;> fin_cases i <;> fin_cases j <;> norm_num [polarization]
  refine ⟨by simp [affineJet, translation], ?_⟩
  simp only [affineJet, translation, velocity, map_zero, add_zero]
  refine (mul_bound zero_le_one ha x).trans ?_
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left hx (by norm_num)

private theorem probe_zero (a : Label) : globalProbe 0 a = probe a := by
  simp [globalProbe, moment]

private theorem cost_le (hR : 1 ≤ R) (a : Label) : cost R a ≤ R := by
  unfold cost
  split <;> first | exact le_rfl | exact hR

theorem affine_vertex_bound (p : Part) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (a b : Label) :
    |vertexChain (affineJet (polarization p)) x (probe a) (probe b)| ≤ 504 * R ^ 2 := by
  have ht := zero_le_one.trans hR
  have h₀ : ‖(0 : Point 2) - 0‖ ≤ R := by simpa using ht
  have h := (gauge_affine p hx).first_bound (by simpa using hx : ‖x - 0‖ ≤ R) h₀ h₀ a b
  rw [probe_zero, probe_zero] at h
  refine h.trans ?_
  have ha := cost_nonneg ht a
  have hb := cost_nonneg ht b
  calc
    _ ≤ 168 * 3 * R * R := by
      gcongr
      · exact cost_le hR a
      · exact cost_le hR b
    _ = _ := by ring

theorem affine_flux_bound (p : Part) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    |affineFlux (polarization p) 0 x y| ≤ 9 * R ^ 3 := by
  have hr := (norm_nonneg _).trans hx
  have hz : ‖centroid 0 x y‖ ≤ R := by
    rw [centroid, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
      zero_add]
    linarith [norm_add_le x y]
  have hv := (gauge_affine p hz).2
  simp only [velocity, affineJet, translation, map_zero, add_zero] at hv
  simp only [affineFlux, rigidFlux, translation, velocity, map_zero, add_zero, sub_zero,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (div_le_div_of_nonneg_right (triple_bound _ _ _) zero_le_two).trans ?_
  calc
    _ ≤ 6 * (3 * R) * R * R / 2 := by gcongr
    _ = _ := by ring

theorem affine_edge_bound (p : Part) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (a b d : Label) :
    |edgeChain (affineJet (polarization p)) (affineFlux (polarization p) 0)
      x y (probe a) (probe b) (probe d)| ≤ 8192 * R ^ 3 := by
  have ht := zero_le_one.trans hR
  have h₀ : ‖(0 : Point 2) - 0‖ ≤ R := by simpa using ht
  have hg : Gauge 0 R 3 (meanPair (affineJet (polarization p)) x y) := by
    exact (((gauge_affine p hx).add (gauge_affine p hy)).smul (1 / 2)).mono ht (by norm_num)
  have h := hg.second_bound (by simpa using hx : ‖x - 0‖ ≤ R)
    (by simpa using hy : ‖y - 0‖ ≤ R) h₀ h₀ h₀ a b d
  simp only [probe_zero] at h
  have hv := volume_cost ht 0 0 0 a b d
  simp only [probe_zero] at hv
  have ha := cost_nonneg ht a
  have hb := cost_nonneg ht b
  have hd := cost_nonneg ht d
  unfold edgeChain
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hf := mul_le_mul_of_nonneg_right (affine_flux_bound p hx hy)
    (abs_nonneg (triVolume (probe a) (probe b) (probe d)))
  refine (add_le_add h hf).trans ?_
  have hc : cost R a * cost R b * cost R d ≤ R * R * R := by
    gcongr
    · exact cost_le hR a
    · exact cost_le hR b
    · exact cost_le hR d
  linear_combination 9 * hv + 7290 * hc + 902 * (pow_nonneg ht 3)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
