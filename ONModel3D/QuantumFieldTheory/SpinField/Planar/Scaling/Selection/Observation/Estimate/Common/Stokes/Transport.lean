module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Green
import Mathlib.Topology.Instances.Matrix

/-! Pull a smooth vector potential back to the unit square using
rays from the first vertex of a triangle. No nondegeneracy
assumption is needed for the vertices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical MeasureTheory QFTInfra.Foundation
open Stress.Fixed.Construction.Response.Flux (green square point ray)
open scoped ContDiff

private theorem deriv_dot {f g : ℝ → Point 2} {x : ℝ} {a b : Point 2}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (a ⬝ᵥ g x + f x ⬝ᵥ b) x := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun i _ => ((hasDerivAt_pi.mp hf) i).mul ((hasDerivAt_pi.mp hg) i))

theorem transport {F : Point 2 → Point 2} (hF : ContDiff ℝ ∞ F) (x y z : Point 2) :
    square (fun s t =>
      fderiv ℝ F (point x y z s t) (ray x y z t) ⬝ᵥ (s • (z-y)) -
      fderiv ℝ F (point x y z s t) (s • (z-y)) ⬝ᵥ ray x y z t) =
      (∫ t in (0:ℝ)..1, F (y + t • (z-y)) ⬝ᵥ (z-y)) -
      (∫ s in (0:ℝ)..1, F (x + s • (z-x)) ⬝ᵥ (z-x)) +
      (∫ s in (0:ℝ)..1, F (x + s • (y-x)) ⬝ᵥ (y-x)) := by
  let a (s t : ℝ) := F (point x y z s t) ⬝ᵥ (s • (z-y))
  let b (s t : ℝ) := F (point x y z s t) ⬝ᵥ ray x y z t
  let u (s t : ℝ) := fderiv ℝ F (point x y z s t) (ray x y z t) ⬝ᵥ (s • (z-y)) +
    F (point x y z s t) ⬝ᵥ (z-y)
  let v (s t : ℝ) := fderiv ℝ F (point x y z s t) (s • (z-y)) ⬝ᵥ ray x y z t +
    F (point x y z s t) ⬝ᵥ (z-y)
  have hf := hF.continuous
  have hd := hF.differentiable (by simp)
  have hc := hF.continuous_fderiv (by simp)
  have hu : Continuous u.uncurry := by
    unfold u Function.uncurry point ray
    fun_prop
  have hv : Continuous v.uncurry := by
    unfold v Function.uncurry point ray
    fun_prop
  have ha (s t : ℝ) : HasDerivAt (fun r => a r t) (u s t) s := by
    have hp : HasDerivAt (fun r => point x y z r t) (ray x y z t) s := by
      simpa only [point, one_smul] using
        (((hasDerivAt_id' s).smul_const (ray x y z t)).const_add x)
    have h := (hd _).hasFDerivAt.comp_hasDerivAt s hp
    have hw : HasDerivAt (fun r : ℝ => r • (z-y)) (z-y) s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const (z-y)
    exact deriv_dot h hw
  have hb (s t : ℝ) : HasDerivAt (b s) (v s t) t := by
    have hr : HasDerivAt (ray x y z) (z-y) t := by
      simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const (z-y)).const_add (y-x))
    have hp : HasDerivAt (point x y z s) (s • (z-y)) t := (hr.const_smul s).const_add x
    exact deriv_dot ((hd _).hasFDerivAt.comp_hasDerivAt t hp) hr
  have hu₁ (t : ℝ) : a 1 t - a 0 t = F (y + t • (z-y)) ⬝ᵥ (z-y) := by
    simp only [a,point,one_smul,zero_smul,dotProduct_zero,sub_zero]
    rw [ray, ← add_assoc, show x + (y-x) = y by abel]
  have hv₀ (s : ℝ) : b s 0 = F (x + s • (y-x)) ⬝ᵥ (y-x) := by
    simp only [b,point,ray,zero_smul,add_zero]
  have hv₁ (s : ℝ) : b s 1 = F (x + s • (z-x)) ⬝ᵥ (z-x) := by
    have he : ray x y z 1 = z-x := by unfold ray; rw [one_smul]; abel
    simp only [b,point,he]
  have hi (w : Point 2) :
      IntervalIntegrable (fun s : ℝ => F (x + s • (w-x)) ⬝ᵥ (w-x)) volume 0 1 :=
    (show Continuous (fun s : ℝ => F (x + s • (w-x)) ⬝ᵥ (w-x)) by fun_prop).intervalIntegrable ..
  have h := green (a := a) (b := b) hu hv ha hb
  simp only [u,v,add_sub_add_right_eq_sub,hu₁,hv₁,hv₀,
    intervalIntegral.integral_sub (hi z) (hi y)] at h
  rw [h]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
