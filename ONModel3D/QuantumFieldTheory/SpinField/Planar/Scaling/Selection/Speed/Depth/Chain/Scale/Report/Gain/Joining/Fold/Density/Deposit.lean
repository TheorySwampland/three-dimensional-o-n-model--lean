module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Hole

/-! Integrate the same finite response in physical volume. The remaining error is one linear reading of the unsummed cylinder derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density

open Reference Finset PowerSeries WordJet MeasureTheory Critical QFTInfra.Foundation
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Profile.Panel A) (U : ℤ → Reference.Expansion ℕ A X)
    (s j : ℕ) (v : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)

local notation "G" => Profile.test U s (-(j:ℤ)) (S := T.sites)

def sheet (c : Site) : Direction :=
  pulse T G x (hole U s j v x y c)

def deposit (a : Spacing) (W : Finset Site) (n : ℕ) : Point 2 → ℝ :=
  paint a W (fun c => coeff n (sheet T U s j v x y c))

def remainder (W : Finset Site) (f : T.Test) : Direction :=
  tangent (G f) x y - ∑ c ∈ W, hole U s j v x y c f

variable (a : Spacing) (W : Finset Site) (n : ℕ)

theorem deposit_integrable : Integrable (deposit T U s j v x y a W n) :=
  paint_integrable _ _ _

theorem deposit_integral :
    (∫ z, deposit T U s j v x y a W n z) =
      coeff n (pulse T G x (fun f => ∑ c ∈ W, hole U s j v x y c f)) := by
  rw [deposit,paint_integral,pulse_sum T G x W (hole U s j v x y),map_sum]
  rfl

variable [FiniteDimensional ℝ X]

theorem derivative :
    fderiv ℝ (fun z => coeff (n+1) (T.series G z)) x y -
      (∫ z, deposit T U s j v x y a W n z) =
        coeff n (pulse T G x (remainder T U s j v x y W)) := by
  rw [response T G (Profile.test_graded U s _),deposit_integral,← map_sub,← pulse_sub]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density
end
