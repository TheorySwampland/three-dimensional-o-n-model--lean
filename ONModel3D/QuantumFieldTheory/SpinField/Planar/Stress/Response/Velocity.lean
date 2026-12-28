module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Insertion
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Calculus

/-! Solenoidal velocities on the XY magnetic windows. We use the planar
stream function from Ising III, Lower/Velocity, and the axis calculus of the
joint stiffness observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (axisDerivative_comm compact_axisDerivative
  tsupport_axisDerivative_subset)
open scoped Topology ContDiff

/-- A curl of a compactly supported potential in the third direction. -/
def velocity (ψ : RealTest) : Fin 3 → RealTest :=
  ![axisDerivative 1 ψ, -axisDerivative 0 ψ, 0]

theorem velocity_curl (ψ : RealTest) :
    velocity ψ = StatisticalMechanics.Stiffness.Joint.curl ![0, 0, ψ] := by
  funext i
  fin_cases i <;> simp [velocity, StatisticalMechanics.Stiffness.Joint.curl]

theorem velocity_compact {ψ : RealTest} (h : HasCompactSupport ⇑ψ) :
    ∀ i, HasCompactSupport ⇑(velocity ψ i) := by
  intro i
  fin_cases i
  · exact compact_axisDerivative 1 h
  · exact (compact_axisDerivative 0 h).neg
  · exact HasCompactSupport.zero

theorem velocity_trace (ψ : RealTest) (x : Point 2) : (strain (velocity ψ) x).trace = 0 := by
  rw [trace_strain, velocity_curl]
  change StatisticalMechanics.Stiffness.Joint.div
    (StatisticalMechanics.Stiffness.Joint.curl ![0,0,ψ]) x = 0
  rw [StatisticalMechanics.Stiffness.Joint.div_curl]
  rfl

theorem strain_diag (v : Fin 3 → RealTest) (x : Point 2) (i : Fin 3) :
    strain v x i i = axisDerivative i (v i) x := by
  change (_ + _) / 2 = fderiv ℝ (v i) x (Pi.single i 1)
  ring

theorem velocity_diagonal (ψ : RealTest) (x : Point 2) :
    component (strain (velocity ψ) x) .diagonal =
      axisDerivative 0 (axisDerivative 1 ψ) x • polarization .diagonal := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [component, Matrix.diagonal_apply_eq, Matrix.diag_apply, strain_diag]
    fin_cases i <;> simp [velocity, polarization, axisDerivative_comm 1 0]
  · rw [component, Matrix.diagonal_apply_ne _ hij]
    fin_cases i <;> fin_cases j <;> simp_all [polarization]

theorem velocity_off {ψ : RealTest} {x : Point 2} (hx : x ∉ tsupport ⇑ψ) :
    ∀ᶠ y in 𝓝 x, ∀ i, velocity ψ i y = 0 := by
  filter_upwards [isClosed_tsupport ψ |>.isOpen_compl.mem_nhds hx] with y hy i
  have hzero (j : Fin 3) : axisDerivative j ψ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hy (tsupport_axisDerivative_subset j ψ h)
  fin_cases i <;> simp [velocity, hzero]

/-- Flatness on an open neighborhood excludes the strain from the support. -/
theorem strain_off {v : Fin 3 → RealTest} {x : Point 2} {a : Point 2}
    (h : ∀ᶠ y in 𝓝 x, ∀ i, v i y = a i) :
    x ∉ tsupport (strain v) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [h.eventually_nhds] with y hy
  have hz (i : Fin 3) : fderiv ℝ (v i) y = 0 := by
    have he : ⇑(v i) =ᶠ[𝓝 y] fun _ => a i := hy.mono fun _ h' => h' i
    rw [he.fderiv_eq, fderiv_const_apply]
  ext i j
  simp [strain, hz]

/-- Two disjoint scalar windows in the first real magnetic component. The
velocity equals a rigid translation near the first and vanishes near the second.
The case of a velocity supported away from both windows has speed zero. -/
structure Test where
  left : RealTest
  right : RealTest
  stream : RealTest
  speed : ℝ
  compact_left : HasCompactSupport ⇑left
  compact_right : HasCompactSupport ⇑right
  compact_stream : HasCompactSupport ⇑stream
  apart : Disjoint (tsupport ⇑left) (tsupport ⇑right)
  inner : ∀ x ∈ tsupport ⇑left, ∀ᶠ y in 𝓝 x, ∀ i,
    velocity stream i y = (Pi.single 0 speed : Point 2) i
  outer : ∀ x ∈ tsupport ⇑right, ∀ᶠ y in 𝓝 x, ∀ i, velocity stream i y = 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
