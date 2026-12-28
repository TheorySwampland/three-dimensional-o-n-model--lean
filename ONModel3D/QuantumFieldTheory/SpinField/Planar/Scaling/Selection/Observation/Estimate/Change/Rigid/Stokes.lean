module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Regular

/-! # Explicit size bounds for the Stokes jet and its cut potential -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Posterior
open Mesh.Chain (MeanAbs observedTable Jet Potential)
open Mesh.Chain.Detector (joint)
open Mesh.Root (Trim Nets)
open Response.Probe (Sample Bounds normal unitMixed)
open Equator.Trace.Source.Local

open Discrete.Common
open Response.Flux (field angular)
open Matrix

variable {A : Stokes.Potential} {K R : ℝ}

private theorem axial_bound (hK : 0 < K)
    (ha : ∀ i j, ∀ x, ‖A i j x‖ ≤ K) (x : Point 2) :
    ‖field (Stokes.axial A) x‖ ≤ 2 * K := by
  have hs (i j) : ‖A i j x - A j i x‖ ≤ 2 * K := by
    rw [two_mul]
    exact (norm_sub_le ..).trans (add_le_add (ha _ _ _) (ha _ _ _))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · exact hs 1 2
  · exact hs 2 0
  · exact hs 0 1

theorem cut_bound (hK : 0 < K)
    (ha : ∀ i j, ∀ x, ‖A i j x‖ ≤ K) (x y : Point 2) :
    |Stokes.cutLine A x y| ≤ 6 * K := by
  unfold Stokes.cutLine
  split
  next he =>
    have hd : ‖y-x‖ ≤ 1 := by
      rw [norm_sub_rev]
      exact (Collision.norm_le_radius _).trans he
    unfold Stokes.line
    refine Response.Flux.integral_le fun t _ => ?_
    refine (Chain.dot_bound _ _).trans ?_
    calc
      _ ≤ 3 * (2*K) * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left (axial_bound hK ha _) (by norm_num)) hd
        (norm_nonneg _) (by positivity)
      _ = 6 * K := by ring
  next => rw [abs_zero]; positivity

/-- For a matrix potential with uniformly bounded derivatives the
zeroth order jet cost stays independent of the table radius. -/
theorem stokes_bound (hR : 1 ≤ R) (hK : 0 < K)
    (ha : ∀ i j k, k ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ k (A i j) x‖ ≤ K) :
    Chain.LocalBound (Stokes.motion A) (Stokes.boundary A) 0 R (18 * K) 0 ∧
    ∀ x y, |Stokes.cutLine A x y| ≤ 6 * K := by
  let v := field (Stokes.velocity A)
  have h₀ (i j x) : ‖A i j x‖ ≤ K := by
    simpa only [norm_iteratedFDeriv_zero] using ha i j 0 (by decide) x
  have hc := cut_bound hK h₀
  have hv (x) : ‖v x‖ ≤ 6 * K := by
    simpa only [norm_iteratedFDeriv_zero] using
      Stokes.field_bound (n := 0) A x (fun i j => ha i j _ (by decide) x)
  have hw (x) : ‖angular (fderiv ℝ v x)‖ ≤ 6 * K := by
    refine (Response.Flux.angular_norm _).trans ?_
    rw [← norm_iteratedFDeriv_one]
    exact Stokes.field_bound A x (fun i j => ha i j _ (by decide) x)
  refine ⟨⟨?_,?_,?_⟩, hc⟩
  · intro x _
    rw [pow_zero, mul_one]
    exact (hw x).trans (by linarith)
  · intro x hx
    change ‖Chain.velocity (Response.Flux.jet v (fderiv ℝ v) x) 0‖ ≤ _
    rw [Response.Flux.velocity_jet, Nat.zero_add, pow_one]
    have hu : ‖(0 : Point 2) - x‖ ≤ R := by rw [norm_sub_rev]; exact hx
    have hd := (Chain.cross_bound (0-x) _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hu zero_le_two) (hw x)
        (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add (hv x) hd).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hR hK.le]
  · intro x y z _ _ _
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR))
    unfold Stokes.boundary Chain.edgeFlux
    refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_sub _ _) le_rfl) ?_)
    linarith only [hc x y, hc y z, hc x z]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end
