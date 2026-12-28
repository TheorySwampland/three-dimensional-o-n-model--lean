module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Triangle

/-! The divergence of the alternating part of a matrix potential
is the curl of the associated three-component potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical Stress QFTInfra.Foundation Matrix
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (curl div_curl compact_curl)

abbrev Potential := Fin 3 → Fin 3 → RealTest

def velocity (A : Potential) (i : Fin 3) : RealTest :=
  ∑ j, axisDerivative j (A i j - A j i)

def axial (A : Potential) : Fin 3 → RealTest :=
  ![A 1 2 - A 2 1, A 2 0 - A 0 2, A 0 1 - A 1 0]

theorem velocity_apply (A : Potential) (i : Fin 3) (p : Point 2) :
    velocity A i p = ∑ j,
      (fderiv ℝ (A i j) p (Pi.single j 1) - fderiv ℝ (A j i) p (Pi.single j 1)) := by
  simp only [velocity, Fin.sum_univ_three, map_sub]
  rfl

theorem differential_velocity (A : Potential) (i b : Fin 3) (p : Point 2) :
    fderiv ℝ (velocity A i) p (Pi.single b 1) = ∑ j,
      (fderiv ℝ (axisDerivative j (A i j)) p (Pi.single b 1) -
       fderiv ℝ (axisDerivative j (A j i)) p (Pi.single b 1)) := by
  change axisDerivative b (velocity A i) p = _
  simp only [velocity, Fin.sum_univ_three, map_sub, map_add]
  rfl

theorem velocity_curl (A : Potential) : velocity A = curl (axial A) := by
  funext i
  fin_cases i <;> simp [velocity, axial, curl, Fin.sum_univ_three] <;> abel

theorem velocity_trace (A : Potential) (x : Point 2) : (strain (velocity A) x).trace = 0 := by
  rw [trace_strain,velocity_curl]
  change StatisticalMechanics.Stiffness.Joint.div (curl (axial A)) x = 0
  rw [div_curl]
  rfl

theorem velocity_compact {A : Potential} (h : ∀ i j, HasCompactSupport ⇑(A i j)) :
    ∀ i, HasCompactSupport ⇑(velocity A i) := by
  rw [velocity_curl]
  refine compact_curl ?_
  intro i
  fin_cases i
  · exact (h 1 2).sub (h 2 1)
  · exact (h 2 0).sub (h 0 2)
  · exact (h 0 1).sub (h 1 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
end
