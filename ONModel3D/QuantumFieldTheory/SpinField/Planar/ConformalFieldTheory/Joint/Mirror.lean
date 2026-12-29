module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror.Internal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror.Congruence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror.Positive

/-!
# What the lattice alone says about the joint kernel

The fields of the joint limit which need no point splitting: the given
magnetic words, linearity, internal symmetry, and the two pure
restrictions with their normalized two- and three-point functions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror

open Critical.Interaction hiding radius
open Critical NonGaussian MeasureTheory Function
open QFTInfra.Foundation QFTInfra.CFT

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
  {K : Kernel 2} {Δ C : ℝ} {U : LocalTensor} {G : Mixed}

/-- The current kernel is read from the words without a stress tensor. -/
theorem current_kernel {P : Current.Mixed}
    (hP : HasLatticeCorrelations ν (Current.observable z) P)
    (hG : HasLatticeCorrelations ν (observable z U) G)
    (h : Current.IsCurrentKernel K Δ C P) :
    Current.IsCurrentKernel K Δ C (CurrentStressKernel.currents G) :=
  currentKernel_congr (fun _ l _ hx => currents_eq hP hG l hx) h

/-- The stress coefficient is read from the words without a current. -/
theorem stress_coefficient {Q : ScalarStressKernel 2 (Fin 2)}
    (hQ : HasLatticeCorrelations ν (stressObservable z U) Q)
    (hG : HasLatticeCorrelations ν (observable z U) G) (h : HasStressCoefficient Q C) :
    HasStressCoefficient (Joint.stress G) C :=
  stressCoefficient_congr (fun _ l _ hx => stress_eq hQ hG l hx) h

theorem stress_conformal {Q : ScalarStressKernel 2 (Fin 2)}
    (hQ : HasLatticeCorrelations ν (stressObservable z U) Q)
    (hG : HasLatticeCorrelations ν (observable z U) G)
    (h : ScalarStressKernel.IsConformal Q fun _ => Δ) :
    ScalarStressKernel.IsConformal (Joint.stress G) fun _ => Δ :=
  stressConformal_congr (fun _ l _ hx => stress_eq hQ hG l hx) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror
end
