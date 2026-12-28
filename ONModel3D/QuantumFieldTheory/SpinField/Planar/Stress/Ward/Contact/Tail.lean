module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner

/-! The signed near-center tail follows from the magnetic scaling limit
for every real point-splitting coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion

open QFTInfra.CFT Contact
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {n : ℕ} {x : Point 2} {y : Config 2 (n+1)} {u v : ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

theorem magnetic_compat (K₀ : Kernel 2) (m : ℕ) (l : Fin m → Fin 2) (z : Config 2 m)
    (_hz : Function.Injective z) : magneticExtension K₀ m (.inl ∘ l) z = K₀ m l z :=
  congrFun (magneticExtension_spin K₀ m l) z

theorem magnetic_centerTail (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (B : ℝ) : HasCenterTail (magneticExtension K₀) Δ B := by
  intro m f hf A hA
  cases m with
  | zero =>
    intro ε hε
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      simp [centerMask,hε]
  | succ m =>
    have hg := magneticExtension_conformal hν hS h
    obtain ⟨C,hC,hstep⟩ := removed_step hν hS h (magnetic_compat K₀) hg B hf hA
    have hi : SmallBall K₀ Δ B f A := fun _ hd =>
      Fixed.Construction.ContactGrid.magneticSplit_center_small hν hS h B hf hA hd
    exact hstep.tail hC (hi.inner (magnetic_compat K₀))

/-- Deleting a shrinking neighborhood of the stress center changes the
point-split integral by a vanishing signed error. Only the purely magnetic
values of the mixed kernel at distinct points are prescribed. -/
theorem centerTail_of_scaling (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (B : ℝ) (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K₀ m l z) : HasCenterTail G Δ B := by
  intro m f hf A hA ε hε
  filter_upwards [magnetic_centerTail hν hS h B m f hf A hA ε hε] with j hj
  filter_upwards [self_mem_nhdsWithin, hj] with t ht he
  change |removed G Δ B f A t j| < ε
  rw [removed_eq_magnetic hG f A ht]
  exact he

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
