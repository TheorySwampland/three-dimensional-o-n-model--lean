module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic.Polynomial

/-! # Directional derivatives of the local cubic at its center -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Discrete (diff)
open Detector (point)
open QFTInfra.Foundation
open scoped ContDiff Topology

variable {F : Fin 3 → Point 2 → ℝ}

theorem lift_derivative (o : Point 2) (c : ℝ) (hf : ∀ i, ContDiff ℝ ∞ (F i))
    (p : Point 2) (j : Fin 3) :
    fderiv ℝ (lift o c F) p (Pi.single j 1) =
      F j p + lift o 0 (fun i q => fderiv ℝ (F i) q (Pi.single j 1)) p := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun i (q : Point 2) => (q i - o i) * F i q) fun i _ =>
      ((hasFDerivAt_apply (𝕜 := ℝ) i p).sub_const (o i)).mul
        (((hf i).differentiable (by simp) p).hasFDerivAt)
  have he : ∀ i : Fin 3, (Pi.single j 1 : Point 2) i = if j = i then 1 else 0 := by
    intro i
    by_cases h : j = i
    · simp [h]
    simp [h]
  rw [show lift o c F = (fun q => c + ∑ i, (q i - o i) * F i q) by rfl,
    (h.const_add c).fderiv,sum_apply]
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.proj_apply,he,
    mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,lift,zero_add,add_comm]

theorem lift_at (o : Point 2) (c : ℝ) (hf : ∀ i, ContDiff ℝ ∞ (F i)) (j : Fin 3) :
    fderiv ℝ (lift o c F) o (Pi.single j 1) = F j o := by
  rw [lift_derivative _ _ hf,lift_center,add_zero]

variable (a : Spacing) (f : Site → ℝ) (z : Site)

theorem commute (i j : Fin 3) :
    diff a i (diff a j f) z = diff a j (diff a i f) z := by
  have he (i j) : diff a i (diff a j f) z = a.val⁻¹/2 * (a.val⁻¹/2 *
      Equator.Trace.Difference.delta i (Equator.Trace.Difference.delta j f) z) := by
    rw [diff,diff,diff,← mul_sub]
    rfl
  rw [he,he,Equator.Trace.Difference.commute]

theorem derivative (j : Fin 3) :
    fderiv ℝ (poly a f z) (point a z) (Pi.single j 1) = linear a f z j := by
  rw [poly,lift_at _ _ (slope_smooth a f z),slope,lift_center]

theorem hessian (i j : Fin 3) :
    fderiv ℝ (fun p => fderiv ℝ (poly a f z) p (Pi.single j 1))
      (point a z) (Pi.single i 1) = diff a i (diff a j f) z := by
  let o := point a z
  let X := slope a f z
  let Y (k : Fin 3) (p : Point 2) := fderiv ℝ (X k) p (Pi.single j 1)
  have hX (k) : ContDiff ℝ ∞ (X k) := slope_smooth a f z k
  have hY (k) : ContDiff ℝ ∞ (Y k) :=
    ((hX k).fderiv_right (by simp)).clm_apply contDiff_const
  have he : (fun p => fderiv ℝ (poly a f z) p (Pi.single j 1)) =
      fun p => X j p + lift o 0 Y p := funext fun _ => lift_derivative o (f z) hX _ j
  rw [he,fderiv_fun_add ((hX j).differentiable (by simp) o)
    ((lift_smooth o 0 hY).differentiable (by simp) o),add_apply,lift_at o 0 hY]
  simp only [Y,X,slope,o, lift_at _ _ (square_smooth a f z _),square,lift_center]
  rw [commute a f z j i,add_halves]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic
end
