module

public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Assembly.Stabilizer
public import ONModel3D.StatisticalMechanics.Stiffness.Planar.Growth
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Matrix
public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Planar

/-! At zero magnetization every twist response of the planar model vanishes. The
subquadratic susceptibility gives `o(1/t)` decay on each axis, and the plane
inequality carries this decay to the twist kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open MeasureTheory Assembly

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem response_zero_of_two (hβ : 0 < β) (hz : spontaneousMagnetization 2 β = 0)
    (hν : IsPhase β ν) {T S : SpinSpace 2 →L[ℝ] SpinSpace 2} (hT : T.adjoint = -T)
    (hS : S.adjoint = -S) : HasResponse β ν T S 0 := by
  obtain ⟨p, q, hpq, _⟩ := Generator.exists_plane (N := 2) rfl
  have hk := planeRotation_skew (pole p) (pole q)
  have hr : HasResponse β ν (planeRotation (pole p) (pole q)) (planeRotation (pole p) (pole q)) 0 :=
    planar_response_zero hβ hν.stationary hν.gibbs (inner_pole hpq)
      (fun i j => (hasSymbol_twistSymbol hβ hν hk hk i j).1)
      (fun i j => (hasSymbol_twistSymbol hβ hν hk hk i j).2)
      (fun _ hz h₀ => twistMatrix_posSemidef hβ hν hk (interior_subset hz) h₀)
      (axial_decay hβ hz hν.stationary hν.gibbs)
  rw [planeRotation_pole] at hr
  exact hν.response_zero hβ hz hpq hr hT hS

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
