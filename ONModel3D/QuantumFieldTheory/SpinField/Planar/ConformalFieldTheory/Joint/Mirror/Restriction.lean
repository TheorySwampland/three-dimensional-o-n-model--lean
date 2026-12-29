module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Unique

/-!
# The two pure restrictions of the joint kernel

Words without a stress tensor use only the spins and the bond current.
Words without a current use only the two spin components and the local
tensor. Both restrictions are therefore the known kernels at distinct
points, and the words with spins alone are the given magnetic kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror

open Critical.Interaction hiding radius
open Critical NonGaussian Scaling Filter MeasureTheory Function
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (cell)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
  {U : LocalTensor} {G : Mixed} {n : ℕ}

theorem currents_lattice (hG : HasLatticeCorrelations ν (observable z U) G) :
    HasLatticeCorrelations ν (Current.observable z) (CurrentStressKernel.currents G) :=
  fun n l => hG n (.inl ∘ l)

theorem stress_lattice (hG : HasLatticeCorrelations ν (observable z U) G) :
    HasLatticeCorrelations ν (stressObservable z U) (Joint.stress G) := by
  intro n l D A hA hi
  have he (a : Spacing) : latticeCorrelation ν (observable z U) a
      (Sum.map (fun i => (.inl (Pi.single i 1) : Current.Label)) id ∘ l) =
      latticeCorrelation ν (stressObservable z U) a l := by
    funext p
    refine integral_congr_ae (.of_forall fun σ => Finset.prod_congr rfl fun i _ => ?_)
    rw [comp_apply]
    cases l i <;> rfl
  have h := hG n (Sum.map (fun i => (.inl (Pi.single i 1) : Current.Label)) id ∘ l) D A hA hi
  simp only [he] at h
  exact h

/-- Without a stress tensor the joint kernel is the known current kernel. -/
theorem currents_eq {P : Current.Mixed} (hP : HasLatticeCorrelations ν (Current.observable z) P)
    (hG : HasLatticeCorrelations ν (observable z U) G) (l : Fin n → Current.Label)
    {x : Config 2 n} (hx : Injective x) : CurrentStressKernel.currents G n l x = P n l x :=
  kernel_unique (currents_lattice hG) hP l hx

/-- Without a current the joint kernel is the known stress kernel. -/
theorem stress_eq {Q : ScalarStressKernel 2 (Fin 2)}
    (hQ : HasLatticeCorrelations ν (stressObservable z U) Q)
    (hG : HasLatticeCorrelations ν (observable z U) G) (l : Fin n → Fin 2 ⊕ Frame 2)
    {x : Config 2 n} (hx : Injective x) : Joint.stress G n l x = Q n l x :=
  kernel_unique (stress_lattice hG) hQ l hx

/-- The words with spins alone reproduce the given magnetic kernel. -/
theorem magnetic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : HasLatticeCorrelations ν (observable z U) G) (l : Fin n → Fin 2) {x : Config 2 n}
    (hx : Injective x) : G n (fun i => .inl (Current.spin (l i))) x = K n l x := by
  obtain ⟨a, ha⟩ := exists_seq_tendsto (atBot : Filter Spacing)
  have hv : Vanishing a := tendsto_spacing_zero.comp ha
  have ht := (word_tendsto (currents_lattice hG) (Current.spin ∘ l) hx).comp ha
  refine tendsto_nhds_unique ht ((Stress.Fixed.Construction.spinKernelLimit_of_conformal hν hS h n l x hx a hv
    (fun k => cell (a k) ∘ x) (Current.Lattice.Bound.tendsto_cell hv
      (tendsto_const_nhds (x := x)))).congr fun k => ?_)
  exact (Current.Lattice.Bound.latticeCorrelation_spin ν z (a k) l _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror
end
