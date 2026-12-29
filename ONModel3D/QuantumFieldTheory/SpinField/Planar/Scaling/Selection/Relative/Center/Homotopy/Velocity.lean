module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Homotopy.Radial
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-! # Scalar differentiation of algebraic paths

Every algebraic linear functional sees the same vector derivative.
This determines the velocity in the original module, even for a
linear map with no continuity assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Finset

variable {E F G ι : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] {n m : ℕ} {f : ℝ → E} {g : ℝ → F}

private theorem separate {x y : E} (h : ∀ φ : E →ₗ[ℝ] ℝ, φ x = φ y) : x = y := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  exact fun φ => by rw [map_sub,h,sub_self]

def HasVelocity (f : ℝ → E) (x : E) (t : ℝ) : Prop :=
  ∀ φ : E →ₗ[ℝ] ℝ, HasDerivAt (fun s => φ (f s)) (φ x) t

open Classical in
def velocity (f : ℝ → E) (t : ℝ) : E :=
  if h : ∃ x, HasVelocity f x t then h.choose else 0

theorem HasVelocity.eq {x : E} {t : ℝ} (h : HasVelocity f x t) : velocity f t = x := by
  have hx : ∃ x, HasVelocity f x t := ⟨x,h⟩
  rw [velocity,dite_eq_left hx]
  exact separate fun φ => (hx.choose_spec φ).unique (h φ)

theorem velocity_const (x : E) (t : ℝ) : velocity (fun _ => x) t = 0 := by
  apply HasVelocity.eq
  intro φ
  simpa only [map_zero] using hasDerivAt_const t (φ x)

private theorem powers (f : ℝ → E) (p : ℕ → E)
    (hp : ∀ t : ℝ, f t = ∑ k ∈ range (n+1), t^k • p k) (t : ℝ) :
    HasVelocity f (∑ k ∈ range (n+1), ((k:ℝ)*t^(k-1)) • p k) t := by
  intro φ
  simp only [hp,map_sum,map_smul,smul_eq_mul]
  exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k t).mul_const (φ (p k))

namespace Radial

theorem test (hf : Radial n f) (t : ℝ) (φ : E →ₗ[ℝ] ℝ) :
    HasDerivAt (fun s => φ (f s)) (φ (velocity f t)) t := by
  obtain ⟨p,hp⟩ := hf
  rw [(powers f p hp t).eq]
  exact powers f p hp t φ

/-- Differentiation lowers the original degree by one. -/
theorem velocity (hf : Radial n f) : Radial (n-1) (Center.velocity f) := by
  obtain ⟨p,hp⟩ := hf
  cases n with
  | zero =>
    exact ⟨fun _ => 0,fun t => by rw [(powers f p hp t).eq]; simp⟩
  | succ n =>
    refine ⟨fun k => ((k:ℝ)+1) • p (k+1),?_⟩
    intro t
    rw [(powers f p hp t).eq]
    rw [sum_range_succ']
    simp [smul_smul,mul_comm (t ^ _) ((_ :ℝ)+1)]

theorem eq_zero_value (hf : Radial n f) (h₀ : ∀ t, Center.velocity f t = 0)
    (t : ℝ) : f t = f 0 := by
  apply separate
  intro φ
  exact is_const_of_deriv_eq_zero
    (fun x => (hf.test x φ).differentiableAt)
    (fun x => (hf.test x φ).deriv.trans (by rw [h₀,map_zero])) t 0

theorem velocity_add (hf : Radial n f) {g : ℝ → E} (hg : Radial m g) (t : ℝ) :
    Center.velocity (fun s => f s + g s) t = Center.velocity f t + Center.velocity g t := by
  apply HasVelocity.eq
  intro φ
  simpa only [map_add] using! (hf.test t φ).add (hg.test t φ)

theorem velocity_map (hf : Radial n f) (L : E →ₗ[ℝ] F) (t : ℝ) :
    Center.velocity (fun s => L (f s)) t = L (Center.velocity f t) := by
  apply HasVelocity.eq
  intro φ
  exact hf.test t (φ.comp L)

theorem velocity_sum (s : Finset ι) {u : ι → ℝ → E}
    (hu : ∀ i ∈ s, Radial n (u i)) (t : ℝ) :
    Center.velocity (fun z => ∑ i ∈ s, u i z) t = ∑ i ∈ s, Center.velocity (u i) t := by
  apply HasVelocity.eq
  intro φ
  simp only [map_sum]
  exact HasDerivAt.fun_sum fun i hi => (hu i hi).test t φ


theorem velocity_sub (hf : Radial n f) {g : ℝ → E} (hg : Radial m g) (t : ℝ) :
    Center.velocity (fun s => f s - g s) t = Center.velocity f t - Center.velocity g t := by
  apply HasVelocity.eq
  intro φ
  simpa only [map_sub] using! (hf.test t φ).sub (hg.test t φ)

theorem velocity_bilinear (hf : Radial n f) (hg : Radial m g)
    (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (t : ℝ) :
    Center.velocity (fun s => B (f s) (g s)) t =
      B (Center.velocity f t) (g t) + B (f t) (Center.velocity g t) := by
  obtain ⟨p,hp⟩ := hf
  apply HasVelocity.eq
  intro φ
  rw [(powers f p hp t).eq, map_add, hp]
  have hz (s : ℝ) : φ (B (f s) (g s)) =
      ∑ k ∈ range (n+1),s^k * φ (B (p k) (g s)) := by
    rw [hp,map_sum B,LinearMap.sum_apply,map_sum]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  simp_rw [hz,map_sum B,LinearMap.sum_apply,map_sum,map_smul B,LinearMap.smul_apply,
    map_smul,smul_eq_mul,← sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  exact (hasDerivAt_pow i t).mul (hg.test t (φ.comp (B (p i))))

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
