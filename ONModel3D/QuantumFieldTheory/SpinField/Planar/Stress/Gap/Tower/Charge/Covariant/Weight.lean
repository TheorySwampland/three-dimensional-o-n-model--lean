module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Global.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Rotation

/-!
# Coordinate change in a radial flux test
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

namespace Cubic

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}

open Tier.Ward.Covariant (sign sign_square moved_axis squared_radius coordinate)
open Visitor.Global (scaled scaled_smooth)


theorem preserving (g : Motion) : MeasurePreserving g.loc volume volume := by
  have he : ⇑g.loc = (cubeMatrix g.1 g.2).mulVec := by
    funext x i
    simp [Motion.apply_loc,cubeMatrix,Matrix.mulVec,dotProduct,ite_mul]
  rw [he]
  exact NonGaussian.Harmonic.Magnetic.preserving (Mesh.Chain.cube_ortho g.1 g.2)

theorem integral (g : Motion) (f : Point 2 → ℝ) :
    (∫ x, f (g.loc x)) = ∫ x, f x :=
  (preserving g).integral_comp (g.loc.continuous.measurable.measurableEmbedding g.loc.injective) f

theorem invariant (g : Motion) (r : ℝ) : scaled 0 r ∘ g.loc = scaled 0 r := by
  funext x
  simp only [Function.comp_apply,scaled,sub_zero,← map_smul,Visitor.cutoff,radialCut,
    squared_radius]

theorem gradient (g : Motion) (r : ℝ) (x : Point 2) (i : Fin 3) :
    fderiv ℝ (scaled 0 r) (g.loc x) (axis i) =
      sign g i * fderiv ℝ (scaled 0 r) x (axis (g.1 i)) := by
  have h := ((scaled_smooth 0 r).differentiable (by simp) (g.loc x)).hasFDerivAt
  have hc := h.comp x g.loc.toContinuousLinearMap.hasFDerivAt
  change HasFDerivAt (scaled 0 r ∘ g.loc) _ x at hc
  rw [invariant] at hc
  rw [hc.fderiv,ContinuousLinearMap.comp_apply]
  change _ = sign g i * (fderiv ℝ (scaled 0 r) (g.loc x) (g.loc (axis (g.1 i))))
  rw [moved_axis,map_smul,smul_eq_mul,← mul_assoc,← sq,sign_square,one_mul]

theorem weight_eq (g : Motion) (r : ℝ) (x : Point 2) (i j : Fin 3)
    {V U : Point 2 → Point 2} (h : ∀ p, g.loc (V p) = U (g.loc p)) :
    weight U (scaled 0 r) (g.loc x) i j =
      (sign g i * sign g j) * weight V (scaled 0 r) x (g.1 i) (g.1 j) := by
  rw [weight,weight,gradient,← h x,coordinate]
  ring

end Cubic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
