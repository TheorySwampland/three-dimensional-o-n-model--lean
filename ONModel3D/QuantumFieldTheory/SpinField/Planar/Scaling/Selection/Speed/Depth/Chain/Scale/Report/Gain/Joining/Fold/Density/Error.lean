module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Deposit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Envelope

/-! The residual of the full spatial sum is a single linear functional on cylinder tests, common to the entire measurement panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density

open Reference Finset PowerSeries WordJet
open Actual.Ancestor.Insert (pair)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Finset Site} (U : ℤ → Reference.Expansion ℕ A X) (s j : ℕ)
    (v : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)

variable [FiniteDimensional ℝ X] (W : Finset Site)

def error : ((↥S → A) → ℝ) →ₗ[ℝ] Direction :=
  slope U s j x y - ∑ c ∈ W, single U s j v x y c

theorem error_apply (f : (↥S → A) → ℝ) :
    error U s j v x y W f =
      tangent (Profile.test U s (-(j:ℤ)) f) x y - ∑ c ∈ W, hole U s j v x y c f := by
  rw [error,LinearMap.sub_apply,LinearMap.sum_apply]
  rfl

theorem error_eq (T : Profile.Panel A) :
    ⇑(error (S := T.sites) U s j v x y W) = remainder T U s j v x y W :=
  funext (error_apply U s j v x y W)

open Critical QFTInfra.Foundation MeasureTheory

theorem integral_error (T : Profile.Panel A) (a : Spacing) (n : ℕ) :
    fderiv ℝ (fun z => coeff (n+1) (T.series (Profile.test U s (-(j:ℤ))) z)) x y -
      (∫ z, deposit T U s j v x y a W n z) =
      coeff n (pulse T (Profile.test U s (-(j:ℤ))) x (error U s j v x y W)) := by
  rw [error_eq]
  exact derivative T U s j v x y a W n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density
end
