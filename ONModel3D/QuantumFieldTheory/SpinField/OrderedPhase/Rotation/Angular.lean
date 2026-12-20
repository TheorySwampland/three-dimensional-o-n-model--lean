module

public import ONModel3D.QuantumFieldTheory.SpinField.Definition
public import NonzeroQFT.AngularGeneration
public import NonzeroQFT.AngularStripGlue

/-! Local angular charts for scalar covariances. The strip, real trace
and growth bound follow NonzeroQFT.TwoPointTubeAngular, with an arbitrary
real-valued profile and no prescribed spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (planeRotation planeRotation_add angularVerticalStrip)

def AngularCharts (C : Point 2 → ℝ) : Prop :=
  ∀ (i j : Fin 3), i ≠ j → ∀ (x : Point 2) (t : ℝ), 0 < (planeRotation i j t).mulVec x i →
    ∃ (r B : ℝ) (F : ℂ → ℂ), 0 < r ∧ 0 ≤ B ∧
      DifferentiableOn ℂ F (angularVerticalStrip t r) ∧
      (∀ s : ℝ, |s - t| < r → F s = (C ((planeRotation i j s).mulVec x) : ℂ)) ∧
      ∀ z ∈ angularVerticalStrip t r, ‖F z‖ ≤ B * (1 + |z.im|) * Real.exp (3 * |z.im|)

theorem quarter_periodic {C : Point 2 → ℝ}
    (hquarter : ∀ i j : Fin 3, i ≠ j → ∀ x, C ((planeRotation i j (Real.pi/2)).mulVec x) = C x)
    {i j : Fin 3} (hij : i ≠ j) (x : Point 2) :
    Function.Periodic (fun t : ℝ => (C ((planeRotation i j t).mulVec x) : ℂ)) (Real.pi/2) := by
  intro t
  dsimp only
  rw [add_comm t,planeRotation_add hij,← Matrix.mulVec_mulVec,hquarter i j hij]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
