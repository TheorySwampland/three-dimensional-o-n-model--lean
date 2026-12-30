module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream.Coordinate

/-! Smooth longitudinal primitives and the integral over a complete line segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream

open Critical Filter MeasureTheory QFTInfra.Foundation
open Motion (Velocity Solenoidal)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity velocity_apply)
open Selection.Network.Eliminate.Origin.Cap.Traction (current current_solenoidal)
open scoped Topology ContDiff

variable {i j : Fin 3} {R s t : ℝ} {x : Point 2} {f : Point 2 → ℝ}

def slice (i : Fin 3) (R : ℝ) (f : Point 2 → ℝ) (x : Point 2) (t : ℝ) :=
  ∫ s in (-R)..t, f (line i x s)

def total (i : Fin 3) (R : ℝ) (f : Point 2 → ℝ) (x : Point 2) :=
  slice i R f x R

def primitive (i : Fin 3) (R : ℝ) (f : Point 2 → ℝ) (x : Point 2) :=
  slice i R f x (x i) - Real.smoothTransition (x i) * total i R f x

@[simp] theorem slice_line (i : Fin 3) (R : ℝ) (f : Point 2 → ℝ) (x : Point 2) (s t : ℝ) :
    slice i R f (line i x s) t = slice i R f x t := by
  simp only [slice,line_line]

@[simp] theorem total_line (i : Fin 3) (R : ℝ) (f : Point 2 → ℝ) (x : Point 2) (s : ℝ) :
    total i R f (line i x s) = total i R f x := by
  simp only [total,slice_line]

theorem slice_smooth (hf : ContDiff ℝ ∞ f) (i : Fin 3) (R : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (slice i R f)) := by
  let F (p : Point 2 × ℝ) (t : ℝ) := f (line i p.1 ((p.2 + R)*t + -R))
  have hF : ContDiff ℝ ∞ F.uncurry :=
    hf.comp ((line_smooth i).comp (show ContDiff ℝ ∞
      (fun q : (Point 2 × ℝ) × ℝ => (q.1.1,(q.1.2+R)*q.2 + -R)) by fun_prop))
  have hi : ContDiff ℝ ∞ (fun p => ∫ t in Set.Icc (0:ℝ) 1, F p t) :=
    ContDiff.parametric_integral (f := F) isCompact_Icc (Set.Subset.refl _)
      isCompact_Icc.measure_lt_top.ne hF
  have he : Function.uncurry (slice i R f) =
      fun p : Point 2 × ℝ => (p.2 + R) * ∫ t in Set.Icc (0:ℝ) 1, F p t := by
    funext p
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
    have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
      (fun s => f (line i p.1 s)) (p.2+R) (-R)
    simp only [mul_zero,zero_add,mul_one,add_neg_cancel_right,smul_eq_mul] at h
    exact h.symm
  rw [he]
  exact (contDiff_snd.add contDiff_const).mul hi

theorem total_smooth (hf : ContDiff ℝ ∞ f) (i : Fin 3) (R : ℝ) :
    ContDiff ℝ ∞ (total i R f) :=
  (slice_smooth hf i R).comp (contDiff_id.prodMk contDiff_const)

theorem primitive_smooth (hf : ContDiff ℝ ∞ f) (i : Fin 3) (R : ℝ) :
    ContDiff ℝ ∞ (primitive i R f) := by
  have hi : ContDiff ℝ ∞ (fun x : Point 2 => x i) := by fun_prop
  exact ((slice_smooth hf i R).comp (contDiff_id.prodMk hi)).sub
    ((Real.smoothTransition.contDiff.comp hi).mul (total_smooth hf i R))

theorem slice_deriv (hf : Continuous f) (i : Fin 3) (R : ℝ) (x : Point 2) (s : ℝ) :
    HasDerivAt (slice i R f x) (f (line i x s)) s := by
  have hc : Continuous fun t => f (line i x t) := hf.comp
    (continuous_iff_continuousAt.mpr fun t => (line_deriv i x t).continuousAt)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem primitive_deriv (hf : ContDiff ℝ ∞ f) (i : Fin 3) (R : ℝ) (x : Point 2) :
    fderiv ℝ (primitive i R f) x (Rotation.axis i) =
      f x - deriv Real.smoothTransition (x i) * total i R f x := by
  rw [← slope (primitive_smooth hf i R)]
  have hd := (slice_deriv hf.continuous i R x (x i)).sub
    (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (x i)).hasDerivAt.mul_const (total i R f x))
  simp only [primitive,line_self,slice_line,total_line]
  simpa only [line_at] using! hd.deriv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream
end
