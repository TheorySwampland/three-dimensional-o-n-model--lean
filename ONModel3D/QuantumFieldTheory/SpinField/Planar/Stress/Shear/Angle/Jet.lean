module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Cost
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module

/-! Product rules for the value, velocity and acceleration of a
smooth curve at the angular origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry
open Real Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {x y v w a b : E}

structure Jet (f : ℝ → E) (x v a : E) : Prop where
  smooth : ContDiff ℝ ∞ f
  value : f 0 = x
  velocity : deriv f 0 = v
  acceleration : deriv (deriv f) 0 = a

theorem Regular.jet {F : Point 2 → E} {u z : Point 2} (hf : Regular F) (ho : Ortho u z) :
    Jet (F ∘ arc u z) (F u) (first F u z) (second F u z) :=
  ⟨hf.smooth ho, by rw [Function.comp_apply, arc_zero], rfl, rfl⟩

theorem Jet.hasDeriv (hf : Jet f x v a) (t : ℝ) : HasDerivAt f (deriv f t) t :=
  (hf.smooth.differentiable (by simp) t).hasDerivAt

theorem Jet.hasVelocity (hf : Jet f x v a) : HasDerivAt f v 0 := hf.velocity ▸ hf.hasDeriv 0

theorem Jet.hasAcceleration (hf : Jet f x v a) : HasDerivAt (deriv f) a 0 := by
  rw [← hf.acceleration]
  exact ((contDiff_infty_iff_deriv.mp hf.smooth).2.differentiable (by simp) 0).hasDerivAt

theorem Jet.add (hf : Jet f x v a) (hg : Jet g y w b) :
    Jet (fun t => f t + g t) (x + y) (v + w) (a + b) := by
  refine ⟨hf.smooth.add hg.smooth, by rw [hf.value, hg.value],
    (hf.hasVelocity.add hg.hasVelocity).deriv, ?_⟩
  have he : deriv (fun t => f t + g t) = fun t => deriv f t + deriv g t :=
    funext fun t => ((hf.hasDeriv t).add (hg.hasDeriv t)).deriv
  rw [he]
  exact (hf.hasAcceleration.add hg.hasAcceleration).deriv

theorem Jet.sub (hf : Jet f x v a) (hg : Jet g y w b) :
    Jet (fun t => f t - g t) (x - y) (v - w) (a - b) := by
  refine ⟨hf.smooth.sub hg.smooth, by rw [hf.value, hg.value],
    (hf.hasVelocity.sub hg.hasVelocity).deriv, ?_⟩
  have he : deriv (fun t => f t - g t) = fun t => deriv f t - deriv g t :=
    funext fun t => ((hf.hasDeriv t).sub (hg.hasDeriv t)).deriv
  rw [he]
  exact (hf.hasAcceleration.sub hg.hasAcceleration).deriv

theorem Jet.const_smul (c : ℝ) (hf : Jet f x v a) :
    Jet (fun t => c • f t) (c • x) (c • v) (c • a) := by
  refine ⟨contDiff_const.smul hf.smooth, by rw [hf.value],
    (hf.hasVelocity.const_smul c).deriv, ?_⟩
  have he : deriv (fun t => c • f t) = fun t => c • deriv f t :=
    funext fun t => ((hf.hasDeriv t).const_smul c).deriv
  rw [he]
  exact (hf.hasAcceleration.const_smul c).deriv

theorem Jet.smul {c : ℝ → ℝ} {s t u : ℝ} (hc : Jet c s t u) (hf : Jet f x v a) :
    Jet (fun z => c z • f z) (s • x) (s • v + t • x)
      (s • a + (2 * t) • v + u • x) := by
  refine ⟨hc.smooth.smul hf.smooth, by rw [hc.value, hf.value], ?_, ?_⟩
  · have h := (hc.hasVelocity.smul hf.hasVelocity).deriv
    rw [hc.value, hf.value] at h
    exact h
  · have he : deriv (fun z => c z • f z) =
        fun z => c z • deriv f z + deriv c z • f z :=
      funext fun z => ((hc.hasDeriv z).smul (hf.hasDeriv z)).deriv
    rw [he]
    have h := ((hc.hasVelocity.smul hf.hasAcceleration).add
      (hc.hasAcceleration.smul hf.hasVelocity)).deriv
    rw [hc.value, hf.value, hc.velocity, hf.velocity] at h
    refine h.trans ?_
    module

theorem cos_double_jet : Jet (fun z => cos (2 * z)) 1 0 (-4) := by
  have h (z : ℝ) := ((hasDerivAt_id' z).const_mul (2 : ℝ)).cos
  have he : deriv (fun z => cos (2 * z)) = fun z => -sin (2 * z) * (2 * 1) :=
    funext fun z => (h z).deriv
  refine ⟨by fun_prop, by simp, by rw [he]; simp, ?_⟩
  rw [he]
  have ht := ((((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).sin).neg.mul_const (2 * 1)).deriv
  convert ht using 1
  norm_num

theorem sin_double_jet : Jet (fun z => sin (2 * z)) 0 2 0 := by
  have h (z : ℝ) := ((hasDerivAt_id' z).const_mul (2 : ℝ)).sin
  have he : deriv (fun z => sin (2 * z)) = fun z => cos (2 * z) * (2 * 1) :=
    funext fun z => (h z).deriv
  refine ⟨by fun_prop, by simp, by rw [he]; simp, ?_⟩
  rw [he]
  have ht := ((((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).cos).mul_const (2 * 1)).deriv
  norm_num at ht
  simpa using ht

theorem Jet.cos (hf : Jet f x v a) :
    Jet (fun t => Real.cos (2 * t) • f t) x v (a + (-4 : ℝ) • x) := by
  simpa using cos_double_jet.smul hf

theorem Jet.sin (hf : Jet f x v a) :
    Jet (fun t => Real.sin (2 * t) • f t) 0 ((2 : ℝ) • x) ((4 : ℝ) • v) := by
  simpa only [zero_smul, zero_add, add_zero, show (2 : ℝ) * 2 = 4 by norm_num] using
    sin_double_jet.smul hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end
