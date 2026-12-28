module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Bounds

/-! Recover all center contacts from the critical magnetic theory, the
two fixed-template estimates, and the bounded twist. The same signed
tail estimate handles the continuum insertion via the growing widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction
open NonGaussian

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {a : ℕ → Spacing}
    {D : Calibration} {W : Part → Width} {b : Spacing}

variable {ε F H : ℝ} {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}

/-- One sixteenth of a power remains after restoring the other magnetic
windows and undoing the normalization of the frozen leg. -/
theorem latticeCenterTail_of_twist
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hD : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε F) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (ht : Current.BoundedTwist) :
    LatticeCenterTail ν Δ B z D := by
  obtain ⟨C, hC, hc⟩ := WallGate.cost_inner ht
  have htr := truncation_of_twist hν ht (by norm_num : (7/8 : ℝ) < 1)
  intro a ha w hw _ n f hf' A hA
  exact ContactGrid.lattice_tail hν hS h hD hε hf hs
    ⟨C, hC, eventually_atTop.mpr ⟨2, hc⟩⟩ (WallGate.cost_outer ht) ha
    h.upper (by norm_num) (by norm_num : (0 : ℝ) < 1/16) htr (by norm_num)
    (by norm_num) (by norm_num) hf' hA hw

/-- The center estimate gives the complete lattice assertion for the
original field, including arbitrary overlap and independent schedules. -/
theorem lattice_of_twist
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hD : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε F) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (ht : Current.BoundedTwist)
    (hc : IsConformalStressTensor μ K Δ B G T)
    (hsep : ∀ a, Vanishing a → Separated ν Δ B z D (correlations G) a) :
    IsLatticeStressTensor ν S z μ K Δ B G T D :=
  (latticeCenterTail_of_twist hν hS h hD hε hf hs ht).lattice hν hS h hD hc hsep
    (fun a ha w hw _ => exterior_of_twist hν ht hD hε hf hs a ha w hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
