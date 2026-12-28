module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Average

/-! Compare the two probes after changing each cutoff to a common window.
The truncation error is exactly the signed sum of the two cutoff changes.
The remaining terms have only integer displacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {Ω I K Ω' I' K' : Type*} [MeasurableSpace Ω] [DecidableEq K]
    [MeasurableSpace Ω'] [DecidableEq K'] {U : Update Ω I K} {U' : Update Ω' I' K'}
    {μ : Measure Ω} {μ' : Measure Ω'} {r : ℕ}

/-- The two stages have separate endpoint errors. -/
theorem compare_with_error {X Y E F : Observable}
    (h : U.Regular μ r) (h' : U'.Regular μ' r)
    (he : mean μ U.final = mean μ' U'.final)
    (hx : X - mean μ U.initial = E) (hy : Y - mean μ' U'.initial = F) :
    Y - X = (F - E) + shiftSum r (U.stage.values μ - U'.stage.values μ') := by
  rw [← compare h h' he, ← hx, ← hy]
  abel

/-- The exact comparison in lattice units. The two terms of the cutoff
error concern one mesh each and do not enter the displacement moments. -/
theorem probe_sub (X : Network) (h : ℕ → ℝ) (A : ℝ) (p : Part) (m n : ℕ)
    (hu : U.Regular μ r) (hv : U'.Regular μ' r)
    (he : mean μ U.final = mean μ' U'.final) :
    probe X h A p m - probe X h A p n =
      ((probe X h A p m - mean μ' U'.initial) - (probe X h A p n - mean μ U.initial)) +
        shiftSum r (U.stage.values μ - U'.stage.values μ') :=
  compare_with_error hu hv he rfl rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
