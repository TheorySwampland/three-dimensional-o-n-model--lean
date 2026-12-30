module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.LinearKit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Weight

/-! Writing a pair of radial maps in coordinates preserves the remainder of the elimination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open scoped Ring InnerProductSpace

namespace Coordinate

variable {κ H W : Type} [Fintype κ] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (e : OrthonormalBasis κ ℝ W)
    (f : W →L[ℝ] H) (g : H →L[ℝ] W)

/-- Orthonormal components, with the maximum norm on the coordinates. -/
def chart : W ≃L[ℝ] κ → ℝ := e.toBasis.equivFunL

theorem component (x : W) (i : κ) : chart e x i = ⟪e i,x⟫_ℝ := by
  change e.toBasis.repr x i = _
  rw [e.coe_toBasis_repr_apply,e.repr_apply_apply]

open scoped Classical in
theorem single (i : κ) : (chart e).symm (Pi.single i 1) = e i := by
  apply (chart e).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext j
  rw [component,orthonormal_iff_ite.mp e.orthonormal,Pi.single_apply]

/-- Synthesis from a tuple of coefficients. -/
def synth : (κ → ℝ) →L[ℝ] H := f.comp (chart e).symm.toContinuousLinearMap

/-- Components of the readings. -/
def read : H →L[ℝ] κ → ℝ := (chart e).toContinuousLinearMap.comp g

/-- The inverse pairing, in the same coordinates as the two maps. -/
def dual : (κ → ℝ) →L[ℝ] κ → ℝ :=
  (chart e).toContinuousLinearMap.comp ((g.comp f)⁻¹ʳ.comp (chart e).symm.toContinuousLinearMap)

theorem dual_read (x : H) :
    dual e f g (read e g x) = chart e ((g.comp f)⁻¹ʳ (g x)) := by
  change chart e ((g.comp f)⁻¹ʳ ((chart e).symm (chart e (g x)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem remainder : 1 - (synth e f).comp ((dual e f g).comp (read e g)) =
    Renew.remainder f g (g.comp f)⁻¹ʳ := by
  apply ContinuousLinearMap.ext
  intro x
  change x - f ((chart e).symm (dual e f g (read e g x))) = x - f ((g.comp f)⁻¹ʳ (g x))
  rw [dual_read,ContinuousLinearEquiv.symm_apply_apply]

theorem left (h : IsUnit (g.comp f)) :
    (dual e f g).comp ((read e g).comp (synth e f)) = 1 := by
  apply ContinuousLinearMap.ext
  intro a
  change dual e f g (read e g (synth e f a)) = a
  rw [dual_read]
  change chart e (((g.comp f)⁻¹ʳ * (g.comp f)) ((chart e).symm a)) = a
  rw [Ring.inverse_mul_cancel _ h]
  exact (chart e).apply_symm_apply a

theorem right (h : IsUnit (g.comp f)) :
    ((read e g).comp (synth e f)).comp (dual e f g) = 1 := by
  apply ContinuousLinearMap.ext
  intro a
  change chart e (g (f ((chart e).symm (chart e ((g.comp f)⁻¹ʳ ((chart e).symm a)))))) = a
  rw [ContinuousLinearEquiv.symm_apply_apply]
  change chart e (((g.comp f) * (g.comp f)⁻¹ʳ) ((chart e).symm a)) = a
  rw [Ring.mul_inverse_cancel _ h]
  exact (chart e).apply_symm_apply a

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
