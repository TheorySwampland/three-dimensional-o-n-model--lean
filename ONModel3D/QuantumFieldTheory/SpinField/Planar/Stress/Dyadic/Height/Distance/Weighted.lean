module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Speed

/-! # Uniform variation budget on the old rows

A common information budget gives the same affine prefactor as the
deterministic speed estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Distance

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open scoped ENNReal

open Chain.Table

theorem weighted {I K : Type} [Fintype I] [Fintype K]
    (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I) (X : Family I) (Y : Family K)
    (p : Part) {y : K → Point 2} {L : ℝ} (hpos : ∀ j, ‖y j‖ ≤ L)
    (he : ∀ j x c, X.signal x (e (some j),c) = Y.signal x (j,c))
    {k : ℕ} {D d : ℝ} (hd : 0 ≤ d)
    (h : ∀ j b, Budget k D (loss ν r e X Y j (0,b)) d) :
    (∫ ω, affineCost y (polarization p) (distance ν r e X Y (level k D ω)) ∂law.toMeasure) ≤
      9 * Fintype.card K * L * d :=
  (affine_mean ν r e X Y y (polarization p) he (d := fun _ _ => d) (fun _ _ => hd) h).trans
    (affineCost_bound p hpos hd (fun _ _ => le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Distance
end
