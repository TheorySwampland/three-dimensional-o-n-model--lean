module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Tensor

/-! # Assembly of the joint Euclidean limit

The lattice gives the algebra, the internal symmetry, positivity and the
two pure restrictions. The point splittings give covariance, the two
conservation laws and both Ward identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical.Interaction hiding radius
open Critical NonGaussian Scaling MeasureTheory Function
open QFTInfra.CFT QFTInfra.Foundation QFTInfra.Theory.Symmetry
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ Cj Bj Bt : ℝ}
    {P : Current.Mixed} {Q : ScalarStressKernel 2 (Fin 2)} {T : Stress.Insertion}
    {U : LocalTensor} {G : Mixed}

/-- The two-point coefficient of the stress tensor in Ward units. -/
theorem stress_two (hΔ : 0 < Δ) (hQ : Stress.IsConformalStressTensor μ K Δ Bt Q T) :
    HasStressCoefficient Q (Stress.stressCoefficient Δ Bt) := by
  have hB := hQ.positive
  refine ⟨by unfold Stress.stressCoefficient; positivity, ?_⟩
  intro y hy A B hA hA' hB hB'
  exact hQ.twoPoint y hy A B hA hA' hB hB'

/-- All properties of the joint limit, from the lattice correlations, the
point splittings, the conservation laws and the two Ward identities. -/
theorem jointLimit_of_parts (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hP : Current.IsCurrentKernel K Δ Cj P)
    (hPl : HasLatticeCorrelations ν (Current.observable z) P)
    (hQ : Stress.IsConformalStressTensor μ K Δ Bt Q T)
    (hQl : HasLatticeCorrelations ν (stressObservable z U) Q)
    (hU : IsLocalTensor ν U) (hs : IsSplit Δ Bj Bt P Q G)
    (hG : HasLatticeCorrelations ν (observable z U) G)
    (hc : ScalarCurrentKernel.IsConserved (CurrentStressKernel.currentSlots G))
    (ht : ScalarStressKernel.IsConservedTraceless G)
    (hw : HasConformalWardIdentity G CurrentStressKernel.tensor
      (CurrentStressKernel.dimension fun _ => Δ) CurrentStressKernel.rotate)
    (hq : HasInternalWardIdentity G (fun _ : Unit => Joint.current) (fun _ => vary)) :
    IsJointLimit ν z K Δ Cj (Stress.stressCoefficient Δ Bt) U G where
  observable := hU
  magnetic _ l _ hx := Mirror.magnetic hν hS h hG l hx
  conformal := ⟨primary_correlation hs hQ (Mirror.reflection_positive hν hU hG), hc, ht, hw⟩
  linear _ l _ hx i := Mirror.spin_linear hU hG l hx i
  orthogonal _ l _ hx _ hR := Mirror.internal_symmetry hν hU hG l hx hR
  current := Mirror.current_kernel hPl hG hP
  stress := Mirror.stress_coefficient hQl hG (stress_two (by linarith [h.lower]) hQ)
  charge := hq
  lattice := hG

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
