module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Test
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Direction

/-! The scaled current and the scaled spin component tested by smooth functions.
Each current is read at the midpoint of its bond, continuity/ordered-current.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase (Scale samplePoint fluctuation directionTest)
open QuantumFieldTheory.SpinField.Critical (RealTest)

variable {N : ℕ+}

/-- The midpoint of the positive `i` bond at `x` in physical units. -/
def bondPoint (r : Scale) (i : Fin 3) (x : Site) : Point 2 :=
  samplePoint r x + (2 * r.val)⁻¹ • (Pi.single i 1 : Point 2)

/-- The current field `R^(-3/2) ∑ u_i(midpoint/R) j_i`. -/
def currentField (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (r : Scale) (u : Fin 3 → RealTest)
    (σ : SpinConfiguration N) : ℝ :=
  r.val ^ (-(3:ℝ)/2) * ∑ i, ∑' x : Site, u i (bondPoint r i x) * current β T i x σ

/-- The spin field `R^(-5/2) ∑ f(x/R) ⟪y, σ_x - v⟫`. -/
def spinField (v y : SpinSpace N) (r : Scale) (f : RealTest) (σ : SpinConfiguration N) : ℝ :=
  fluctuation v r σ (directionTest y f)

/-- The sum of the current field and the spin field of one joint test. -/
def jointField (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (v y : SpinSpace N) (r : Scale)
    (w : Test) (σ : SpinConfiguration N) : ℝ :=
  currentField β T r (fun i => w (some i)) σ + spinField v y r (w none) σ

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
