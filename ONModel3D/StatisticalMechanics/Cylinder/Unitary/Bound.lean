module

public import ONModel3D.StatisticalMechanics.Cylinder.Unitary.Representation
import Mathlib.Tactic

/-! The second-layer matrix coefficient satisfies the stabilizer
estimate of oscillator.md (4), uniformly in the first-layer law
and in the transverse translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Unitary

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

open Restriction

variable {N L d : ℕ+} (μ : Measure (Layer N L)) [IsProbabilityMeasure μ] (β : ℝ)
variable {R : Action N d}

theorem U_adjoint (g : GroupO N) (y : Square L) (v w : W μ β) :
    ⟪v,U μ β g y w⟫_ℂ = ⟪U μ β g⁻¹ (-y) v,w⟫_ℂ := by
  have he := U_inner μ β g y (U μ β g⁻¹ (-y) v) w
  rwa [U_mul_inv] at he

theorem U_shift (g : GroupO N) (y : Square L) (v w : W μ β) (h : H N) :
    ⟪v,U μ β (g*h.val) y w⟫_ℂ = ⟪U μ β g⁻¹ (-y) v,rep μ β h w⟫_ℂ := by
  rw [← U_adjoint, rep_apply, ← U_mul, add_zero]

theorem bound (hR : IsType R) (g : GroupO N) (y : Square L) (v w : W μ β) :
    ‖∫ h : H N, conj (LinearMap.trace ℂ _ (R (g*h.val))) * ⟪v,U μ β (g*h.val) y w⟫_ℂ
      ∂Character.haar (H N)‖ ≤ ‖v‖ * ‖w‖ := by
  simp_rw [U_shift μ β g y v w]
  have he := Character.bound_shift hR (continuous_rep μ β) (norm_rep μ β) g
    (U μ β g⁻¹ (-y) v) w
  rwa [U_norm] at he

theorem integrable (hR : IsType R) (g : GroupO N) (y : Square L) (v w : W μ β) :
    Integrable (fun h : H N =>
      conj (LinearMap.trace ℂ _ (R (g*h.val))) * ⟪v,U μ β (g*h.val) y w⟫_ℂ)
      (Character.haar (H N)) := by
  have ht : Continuous fun u => LinearMap.trace ℂ _ (R u) :=
    Character.continuous_trace (A := fun u => R u) hR.2.1
  have hg : Continuous fun h : H N => g * h.val := continuous_const.mul continuous_subtypeVal
  exact ((ht.comp hg).star.mul (continuous_const.inner (𝕜 := ℂ)
    ((continuous_U μ β y w).comp hg))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Unitary
end
