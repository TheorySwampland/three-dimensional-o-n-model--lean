module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Rotate a unit direction into the first coordinate axis in two steps.
The polar identities hold also when the initial projected vector vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Rotation

open QFTInfra.Foundation Real
open Stress.Insertion.Radial

private theorem polar (a b : ℝ) :
    ∃ θ : ℝ, cos θ * a + sin θ * b = ‖Complex.mk a b‖ ∧ cos θ * b - sin θ * a = 0 := by
  let z := Complex.mk a b
  have hc : ‖z‖ * cos z.arg = a := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * sin z.arg = b := Complex.norm_mul_sin_arg z
  refine ⟨z.arg,?_,?_⟩
  · change _ = ‖z‖
    rw [← hc,← hs]
    nlinarith only [congrArg (‖z‖ * ·) (sin_sq_add_cos_sq z.arg)]
  rw [← hc,← hs]
  ring

theorem align {x : Point 2} (hx : Critical.Interaction.radius x = 1) :
    ∃ θ φ : ℝ, plane 0 1 φ (plane 0 2 θ x) = Pi.single 0 1 := by
  have h₀₂ : (0 : Fin 3) ≠ 2 := by decide
  have h₀₁ : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨θ,hθ,h₂⟩ := polar (x 0) (x 2)
  let y := plane 0 2 θ x
  obtain ⟨φ,hφ,h₁⟩ := polar (y 0) (y 1)
  have hz : ‖Complex.mk (y 0) (y 1)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    have hr := congrArg (· ^ 2) hx
    rw [Stress.Geometry.interaction_radius,Stress.Geometry.radius_sq,dotProduct,Fin.sum_univ_three] at hr
    rw [show y 0 = ‖Complex.mk (x 0) (x 2)‖ from
      (plane_left h₀₂ θ x).trans hθ,
      show y 1 = x 1 from plane_other (by decide) (by decide) θ x]
    rw [Complex.sq_norm,Complex.normSq_apply]
    change ‖Complex.mk (x 0) (x 2)‖ * ‖Complex.mk (x 0) (x 2)‖ + x 1 * x 1 = _
    rw [← sq,Complex.sq_norm,Complex.normSq_apply]
    change x 0*x 0 + x 2*x 2 + x 1*x 1 = _
    linarith only [hr]
  refine ⟨θ,φ,?_⟩
  funext i
  fin_cases i
  · simpa [Pi.single_apply] using (plane_left h₀₁ φ y).trans (hφ.trans hz)
  · simpa [Pi.single_apply] using (plane_right h₀₁ φ y).trans h₁
  simpa [Pi.single_apply] using
    (plane_other (show (2 : Fin 3) ≠ 0 by decide) (by decide) φ y).trans
      ((plane_right h₀₂ θ x).trans h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Rotation
end
