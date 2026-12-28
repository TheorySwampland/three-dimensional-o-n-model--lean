module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Strong

/-!
# Independent lattice point splittings of the current

The bond part, the continuum pair and the passage from one to several
insertions are proved. The two hypotheses concern a moving lattice pair:
its replacement by the bond currents in the box prediction, and the
single insertion at coincident points.
-/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory Filter

/-- One moving lattice pair recovers the current on overlapping windows. -/
def HasPairStrongLimit (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (G : Mixed) : Prop :=
  ∀ a : ℕ → Spacing, Vanishing a → ∀ ξ : ℕ → Site, (Probe.pair ξ).Fits a →
    ∀ m (l : Fin m → Fin 2),
      let slots : Fin (m + 1) → Slot := Fin.cons (.inr (.pair ξ)) (.inl ∘ l)
      StrongLimit (fun k x => latticeCorrelation ν (observable ν z k) (a k) slots
        (fun i => site (a k) k (slots i) (x i)))
        (fun k => density G l ((Probe.pair ξ).polarization k))

/-- In the unit of the measured current, moving spin pairs at all
intermediate lengths give the same mixed limits. For a single insertion
one has local L^(12/11) convergence through magnetic coincidences. -/
theorem current_point_splitting_of
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (C B : ℝ) (G : Mixed) (L : Insertion)
    (hJ : IsLatticeCurrent ν S z μ K Δ C G L) (hB : SpinPairMeasurement ν K Δ C B G)
    (ht : BoundedTwist) (hr : Replaces ν) (hp : HasPairStrongLimit ν z G) :
    (∀ ξ : Site, ξ ≠ 0 → 0 < twoPoint ν ξ) ∧
    (∀ᶠ n in atTop, 0 < axialCoefficient ν 0 n) ∧
    HasMixedLimit ν z G ∧ HasStrongLimit ν z K Δ B G := by
  have hc := hJ.continuum.kernel.conformal
  obtain ⟨h₁, h₂⟩ := signs hν hB
  refine ⟨h₁, h₂, ?_, ?_, ?_⟩
  · exact hasMixedLimit hν ht (Bound.boundedPrediction hν ht)
      (Stress.Fixed.Construction.spin_of_twist hν hS h ht) hr hJ.separated hc
  · intro a ha c hf m l
    cases c with
    | bond i =>
      exact Contact.bond_strongLimit_of_twist hν hS h ht hJ.separated
        (fun n l => (hc.correlations.smooth n l).continuousOn) ha i l
    | pair ξ => exact hp a ha ξ hf m l
  · intro m l v hv k hk
    exact Current.Insertion.continuum_strongLimit hν hS h
      (Current.Insertion.pairLimit_of_multiple hB.splitting) hc.correlations.smooth l hv hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
