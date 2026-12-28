module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Strain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Read

/-!
# One signed tail estimate for both contact limits

Only growing radii enter the continuum calculation. The lattice
calculation additionally tests the reference and constant calibrated
radii. Neither estimate cuts off the magnetic diagonals.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}

/-- Signed lattice integral near the distinguished center, in the
order mesh limit followed by removal of the center cutoff. -/
def LatticeCenterTail (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) : Prop :=
  ∀ a, Vanishing a → ∀ w, Fits D a w → BasicWidth w →
    ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
      ∀ A, IsWindow A → LatticeTail ν Δ B z D a (fun _ => w) f A (centerMask n)

theorem LatticeCenterTail.continuum (hl : LatticeCenterTail ν Δ B z D)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hm : ∀ m (l : Fin m → Fin 2) (y : Config 2 m), Function.Injective y →
      G m (.inl ∘ l) y = K m l y) : HasCenterTail G Δ B := by
  intro n f hf A hA
  exact splitTail_of_growing hν hS h hD hm hf hA (fun j => (centerMask_smooth n j).continuous)
    fun a ha R hR => hl a ha (.growing R) hR trivial n f hf A hA

/-- It suffices to compare with a magnetic product away from the
single stress center. -/
theorem LatticeCenterTail.lattice (hl : LatticeCenterTail ν Δ B z D)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hc : IsConformalStressTensor μ K Δ B G T)
    (hsep : ∀ a, Vanishing a → Separated ν Δ B z D (correlations G) a)
    (he : ∀ a, Vanishing a → ∀ w, Fits D a w → BasicWidth w →
      ∀ n, ContactGrid.ExteriorComparison ν Δ B z D a (fun _ => w) n) :
    IsLatticeStressTensor ν S z μ K Δ B G T D :=
  lattice_of_limits h hc hD fun a ha => ⟨hsep a ha, contact_of_center hν hS h hc hD hsep
    (hl.continuum hν hS h hD hc.magnetization) he hl ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
