module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Free

/-! Only coordinate flips and exchange are needed after a truncation.
They survive the conditional expectation and make the sign average
orthogonal to both components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed
open NonGaussian (betaChi)
open Equator.Window.Ramp.Budget.Trial.Relay
open Recovery.Layer.Match

variable {X : Fin 2 → Observable} {A D : Finset Site} {β : ℝ}

theorem Vector.colors (h : Vector X) : Colors X :=
  Colors.of_covariant (V := fun σ => WithLp.toLp 2 (fun i => X i σ)) h

def spin (i : Fin 2) : Observable := fun σ => (σ 0).val i

theorem spin_vector : Vector spin := fun _ _ => rfl

theorem wall_rotate {F : Observable} (hF : Measurable F) (β : ℝ) (D : Finset Site)
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (σ : SpinConfiguration 2) :
    wall β D F (rotateConfig U σ) =
      ∫ τ, F (rotateConfig U τ) ∂(updateLaw β D σ).toMeasure := by
  rw [wall, ← rotate_updateLaw, rotateLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig U).measurable.aemeasurable hF.aestronglyMeasurable]

theorem colors_wall (hx : Colors X) (hf : ∀ i, IsBoundedObservable (X i))
    (β : ℝ) (D : Finset Site) : Colors (fun i => wall β D (X i)) where
  flip i j σ := by
    rw [wall_rotate (hf j).1]
    by_cases he : i = j
    · simp only [hx.flip, ite_eq_left he, integral_neg, wall]
    · simp only [hx.flip, ite_eq_right he, wall]
  swap i j σ := by
    rw [wall_rotate (hf i).1]
    simp only [hx.swap, wall]

private theorem antipodal (σ : SpinConfiguration 2) :
    turn (-1) σ = rotateConfig (toggle 0) (rotateConfig (toggle 1) σ) := by
  funext x
  apply XY.point.injective
  rw [turn,XY.point.apply_symm_apply]
  apply Circle.ext
  rw [Circle.coe_mul,Circle.coe_neg,Circle.coe_one,neg_one_mul]
  change -XY.complexCoord (σ x).val = XY.complexCoord (toggle 0 (toggle 1 (σ x).val))
  rw [← map_neg]
  apply congrArg XY.complexCoord
  ext i
  fin_cases i <;> simp [toggle_apply] <;> rfl

theorem colors_turn (h : Colors X) (i : Fin 2) (σ : SpinConfiguration 2) :
    X i (turn (-1) σ) = -X i σ := by
  rw [antipodal, h.flip, h.flip]
  fin_cases i <;> simp

theorem sign_zero {μ ν : ProbabilityMeasure (SpinConfiguration 2)}
    (a : FreeReference ν μ D) (ha : A ⊆ D) (hx : VectorTest A X)
    (i : Fin 2) (σ : SpinConfiguration 2) :
    (∫ y, inside A (X i) y * Angle.signAverage betaChi μ D A σ y ∂base μ A) = 0 := by
  have hi (τ) : Integrable (fun y => inside A (X i) y * channel betaChi μ D A τ y)
      (base μ A) :=
    ((continuous_inside _ (hx.continuous i)).mul (continuous_channel ..)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he := colors_turn (colors_wall hx.toColors (fun j =>
    .of_continuous (hx.continuous j)) betaChi D) i σ
  simp only [Angle.signAverage, ← mul_div_assoc, mul_add]
  rw [integral_div, integral_add (hi _) (hi _), wall_eq (a.inside A ha).window ha
      (hx.continuous i) (hx.support i), wall_eq (a.inside A ha).window ha
      (hx.continuous i) (hx.support i), he, add_neg_cancel, zero_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
end
