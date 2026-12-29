module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Array.Functional.Basic
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # Conjugating a time filter under reflection -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

/-- Conjugate a linear time filter on both its argument and its value. -/
def dual (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) : (ℤ → ℂ) →ₗ[ℂ] ℂ where
  toFun f := star (p (fun j => star (f j)))
  map_add' f g := by
    change star (p (fun j => star (f j + g j))) =
      star (p (fun j => star (f j))) + star (p (fun j => star (g j)))
    simp only [star_add]
    change star (p ((fun j => star (f j)) + (fun j => star (g j)))) = _
    rw [map_add, star_add]
  map_smul' c f := by
    change star (p (fun j => star (c * f j))) = c * star (p (fun j => star (f j)))
    have h : (fun j => star (c * f j)) = star c • (fun j => star (f j)) := by
      funext j
      simp only [star_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h, map_smul, smul_eq_mul, star_mul, star_star, mul_comm]

@[simp] theorem dual_apply (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (f : ℤ → ℂ) :
    dual p f = star (p (fun j => star (f j))) :=
  rfl

@[simp] theorem dual_dual (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) : dual (dual p) = p := by
  ext f
  simp only [dual_apply, star_star]

/-- Reflect a complex analytic interpolant across the real sampling axis. -/
theorem Samples.conj {n : ℕ} {B q : ℝ} {f : ℤ → ℂ} (hf : Samples n B q f) :
    Samples n B q (fun j => star (f j)) := by
  obtain ⟨R,g,hR,hn,hg,hB,hf⟩ := hf
  have hb (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) : star z ∈ Metric.ball (0 : ℂ) R := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_star] using hz
  refine ⟨R,fun z => star (g (star z)),hR,hn,⟨?_,?_⟩,?_,?_⟩
  · intro z hz
    have hd := hg.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds (hb z hz))
    simpa only [Function.comp_def, star_star] using hd.star_star.differentiableWithinAt
  · have hg' := hg.continuousOn
    rw [closure_ball _ hR.ne'] at hg' ⊢
    refine (hg'.comp continuous_star.continuousOn fun z hz => ?_).star
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_star] using hz
  · intro z hz
    rw [norm_star]
    exact hB _ (by simpa only [Metric.mem_sphere, dist_zero_right, norm_star] using hz)
  · intro j hj
    change star (f j) = star (g (star (j : ℂ)))
    rw [hf j hj, star_intCast]

/-- Conjugation preserves the support estimate and analytic cancellation. -/
theorem Cancellation.dual {m H : ℕ} {p : (ℤ → ℂ) →ₗ[ℂ] ℂ} (hc : Cancellation m H p) :
    Cancellation m H (dual p) := by
  constructor
  · intro f B hB hf
    rw [dual_apply, norm_star]
    exact hc.bound _ B hB fun j hj => by simpa only [norm_star] using hf j hj
  · intro f hf
    rw [dual_apply, norm_star]
    exact hc.analytic _ hf.conj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
