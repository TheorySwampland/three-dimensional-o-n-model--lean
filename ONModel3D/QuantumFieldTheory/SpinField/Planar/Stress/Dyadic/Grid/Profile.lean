module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Read

/-! # Uniform bounds for a scaled point probe and its three translation velocities -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open scoped Topology ContDiff
open QFTInfra.CFT NonGaussian


open Metric
open OrderedPhase.Wick (exists_tile_derivative_bound tile tile_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

theorem window_eq_tile {t : ℝ} (ht : 0 < t) :
    window t = (t ^ 3)⁻¹ • tile (window 1) t ht 0 := by
  apply SchwartzMap.ext
  intro x
  rw [smul_apply, tile_apply]
  change bump t x = (t ^ 3)⁻¹ * bump 1 (t⁻¹ • (x - latticePoint t 0))
  have he : latticePoint t 0 = 0 := by ext; simp [latticePoint]
  simp [bump, he]

private theorem scaled_window :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : Point 2,
      ‖t ^ 4 * window t x‖ ≤ C ∧ ∀ i : Fin 3, ‖t ^ 4 * axisDerivative i (window t) x‖ ≤ C := by
  obtain ⟨C, hC, he⟩ := exists_tile_derivative_bound (window 1)
  refine ⟨C, hC, fun t ht ht' x => ?_⟩
  rw [window_eq_tile ht]
  constructor
  · rw [smul_apply, smul_eq_mul, ← mul_assoc, show t^4 * (t^3)⁻¹ = t by field_simp,
      norm_mul, Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans (he t ht 0 0 x).1
  · intro i
    rw [map_smul, smul_apply, smul_eq_mul, ← mul_assoc,
      show t^4 * (t^3)⁻¹ = t by field_simp, norm_mul, Real.norm_of_nonneg ht.le, mul_comm]
    exact (le_div_iff₀ ht).mp (he t ht 0 i x).2.1

private theorem scaled_average {C t : ℝ} (g : RealTest)
    (he : ∀ x : Point 2, ‖t ^ 4 * g x‖ ≤ C) (b : Spacing) (x : Point 2) :
    |t ^ 4 * Cell.average g b.val x| ≤ C := by
  rw [Cell.average, ← integral_const_mul, ← Real.norm_eq_abs]
  have h := norm_setIntegral_le_of_norm_le_const_ae (μ := volume)
    Cell.compact_cube.measure_lt_top (.of_forall fun y => he (x + b.val • y))
  rwa [Cell.cube_mass, mul_one] at h

theorem scaled_profile :
    ∃ C : ℝ, 0 < C ∧ ∀ b : Spacing, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : Point 2,
      |t ^ 4 * profile b t x| ≤ C ∧ ∀ i : Fin 3, |t ^ 4 * axisDerivative i (profile b t) x| ≤ C := by
  obtain ⟨C, hC, he⟩ := scaled_window
  refine ⟨C, hC, fun b t ht ht' x => ⟨scaled_average _ (fun y => (he t ht ht' y).1) b x, ?_⟩⟩
  intro i
  have he' : axisDerivative i (profile b t) x = Cell.average (axisDerivative i (window t)) b.val x :=
    Cell.probe_derivative i (window t) (compact_bump t) b.val x
  rw [he']
  exact scaled_average _ (fun y => (he t ht ht' y).2 i) b x

theorem profile_support (b : Spacing) (hb : b.val ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    tsupport ⇑(profile b t) ⊆ cthickening 1 (closedBall 0 (7 : ℝ)) := by
  have hu : tsupport ⇑(window t) ⊆ closedBall 0 7 :=
    (support_bump t).trans (closedBall_subset_closedBall
      (by rw [abs_of_pos ht]; linarith))
  exact (Cell.average_support (window t) b.val).trans
    ((cthickening_mono (by rwa [abs_of_pos b.property]) _).trans
      (cthickening_subset_of_subset _ hu))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
