module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Isotropy
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-! The acceleration deficit of a stationary antipodal curve is a
positive kernel. Its diagonal therefore controls the residual of the
frequency-two equation for the velocity autocorrelation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion

open Filter Real
open scoped RealInnerProductSpace Topology

open Shear.Angle (Stationary acceleration)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f v a : ℝ → E}


theorem stationary_deriv (hs : Stationary f) (hd : ∀ t, HasDerivAt f (v t) t) :
    Stationary v := by
  have hh (x y t : ℝ) : ⟪v (x + t), f (y + t)⟫ = ⟪v x, f y⟫ := by
    have hl := ((hd _).comp_add_const x t).inner ℝ (hasDerivAt_const x (f (y + t)))
    have hr := (hd x).inner ℝ (hasDerivAt_const x (f y))
    rw [show (fun z => ⟪f (z + t), f (y + t)⟫) = fun z => ⟪f z, f y⟫ from
      funext fun z => hs z y t] at hl
    simpa using hl.unique hr
  intro x y t
  have hl := (hasDerivAt_const y (v (x + t))).inner ℝ ((hd _).comp_add_const y t)
  have hr := (hasDerivAt_const y (v x)).inner ℝ (hd y)
  rw [show (fun z => ⟪v (x + t), f (z + t)⟫) = fun z => ⟪v x, f z⟫ from
    funext fun z => hh x z t] at hl
  simpa using hl.unique hr

theorem stationary_skew (hs : Stationary f) (hd : ∀ t, HasDerivAt f (v t) t)
    (x y : ℝ) : ⟪f x, v y⟫ + ⟪v x, f y⟫ = 0 := by
  have h := ((hd _).comp_const_add x 0).inner ℝ ((hd _).comp_const_add y 0)
  rw [show (fun z => ⟪f (x + z), f (y + z)⟫) = fun _ : ℝ => ⟪f x, f y⟫ from
    funext (hs x y)] at h
  simpa using h.unique (hasDerivAt_const _ _)

theorem stationary_normal (hs : Stationary f) (hd : ∀ t, HasDerivAt f (v t) t)
    (x : ℝ) : ⟪v x, f x⟫ = 0 := by
  have h := stationary_skew hs hd x x
  rw [real_inner_comm (v x)] at h
  linarith

def deficit (v a : ℝ → E) : ℝ := ‖a 0‖ ^ 2 - 4 * ‖v 0‖ ^ 2

theorem deficit_nonneg (hs : Stationary f) (hp : ∀ t, f (t + π) = f t)
    (hd : ∀ t, HasDerivAt f (v t) t) (ha : ∀ t, HasDerivAt v (a t) t) :
    0 ≤ deficit v a := by
  have h := pow_le_pow_left₀ (by positivity) (acceleration hs hp hd (ha 0)) 2
  unfold deficit
  linarith only [h]

theorem deficit_cross (hs : Stationary f) (hp : ∀ t, f (t + π) = f t)
    (hd : ∀ t, HasDerivAt f (v t) t) (ha : ∀ t, HasDerivAt v (a t) t) (t : ℝ) :
    |⟪a 0, a t⟫ - 4 * ⟪v 0, v t⟫| ≤ deficit v a := by
  have hsub := acceleration (hs.increment t)
    (fun x => by simp only [Shear.Angle.inc, add_right_comm x π t, hp])
    (v := fun x => v (x + t) - v x)
    (fun x => ((hd _).comp_add_const x t).sub (hd x))
    (((ha _).comp_add_const 0 t).sub (ha 0))
  have hadd : Stationary (fun x => f (x + t) + f x) := by
    intro x y s
    simp only [add_right_comm _ s t, inner_add_left, inner_add_right, hs _ _ s]
  have hplus := acceleration hadd (fun x => by simp only [add_right_comm x π t, hp])
    (v := fun x => v (x + t) + v x)
    (fun x => ((hd _).comp_add_const x t).add (hd x))
    (((ha _).comp_add_const 0 t).add (ha 0))
  have hv := stationary_deriv hs hd
  have hw := stationary_deriv hv ha
  have h₁ := pow_le_pow_left₀ (by positivity) hsub 2
  have h₂ := pow_le_pow_left₀ (by positivity) hplus 2
  simp only [zero_add, norm_sub_sq_real, norm_add_sq_real, mul_pow, hv.norm t, hw.norm t,
    real_inner_comm (v 0), real_inner_comm (a 0)] at h₁ h₂
  rw [abs_le, deficit]
  constructor <;> linarith only [h₁, h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion
end
