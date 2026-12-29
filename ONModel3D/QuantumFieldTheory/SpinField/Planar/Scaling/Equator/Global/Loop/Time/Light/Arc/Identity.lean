module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic.Ring

/-! # Gluing the two time orders on a small semicircle

The unweighted semicircle integral is obtained by applying the
primitive identity after removing the common value at the origin.
The signed radius keeps both arcs on one parameter interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc

open Filter MeasureTheory Set Complex
open scoped Real Topology

variable {f g : ℂ → ℂ} {r : ℝ}

def mass (f : ℂ → ℂ) (r : ℝ) : ℂ :=
  ∫ θ in (0:ℝ)..π, f (circleMap 0 r θ)

def edge (f : ℂ → ℂ) (r : ℝ) : ℂ :=
  ∫ θ in (0:ℝ)..π, f (circleMap 0 r θ) * (circleMap 0 r θ * I)

theorem edge_eq (hf : Differentiable ℂ f) (r : ℝ) :
    edge f r = ∫ x in r..-r, f x := by
  obtain ⟨F,hF⟩ := hf.isExactOn_univ
  have ht : edge f r = F (circleMap 0 r π) - F (circleMap 0 r 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ circleMap 0 r)
    · intro x _
      exact (hF _ (mem_univ _)).comp x (hasDerivAt_circleMap _ _ _)
    exact ((hf.continuous.comp (continuous_circleMap _ _)).mul
      ((continuous_circleMap _ _).mul continuous_const)).intervalIntegrable _ _
  rw [ht]
  have hh : (∫ x in r..-r, f x) = F ↑(-r) - F ↑r :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => F x) (fun _ _ => (hF _ (mem_univ _)).comp_ofReal)
      ((hf.continuous.comp continuous_ofReal).intervalIntegrable _ _)
  rw [hh]
  simp [circleMap_zero]

theorem edge_slope (hf : Differentiable ℂ f) (hr : r ≠ 0) :
    edge (dslope f 0) r = (mass f r - π*f 0) * I := by
  have h : ∀ θ, dslope f 0 (circleMap 0 r θ) * (circleMap 0 r θ * I) =
      (f (circleMap 0 r θ) - f 0) * I := by
    intro θ
    have hn : circleMap 0 r θ ≠ 0 := by
      rw [circleMap_zero]
      exact mul_ne_zero (ofReal_ne_zero.mpr hr) (exp_ne_zero _)
    rw [dslope_of_ne _ hn,slope_def_field,sub_zero,← mul_assoc,div_mul_cancel₀ _ hn]
  simp only [edge,h,intervalIntegral.integral_mul_const]
  have ht : Continuous (fun θ => f (circleMap 0 r θ)) :=
    hf.continuous.comp (continuous_circleMap _ _)
  rw [intervalIntegral.integral_sub (ht.intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const]
  simp [mass,Complex.real_smul]

theorem regular (hf : Differentiable ℂ f) : Differentiable ℂ (dslope f 0) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
    hf.differentiableOn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc
end
