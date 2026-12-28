module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition.Continuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference.Polarization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Main

/-!
# A conformal extension of the pure XY magnetic sector

The zero tensor is useful for scalar radial inequalities before constructing
the normalized stress tensor. Only magnetic words survive. Reflection
positivity follows on the original lattice by testing this same set of words.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction Scaling NonGaussian MeasureTheory Filter
open QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Fixed Fixed.Construction
open scoped ContDiff Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ}

/-- Extend the assigned scalar correlations by zero on every word containing
a tensor label. This definition also preserves the assigned values at collisions. -/
def magneticExtension (K : Kernel 2) : ScalarStressKernel 2 (Fin 2) := by
  classical
  exact fun n l => if ∃ i A, l i = .inr A then 0
    else K n (Sum.elim id (fun _ => 0) ∘ l)

theorem magneticExtension_spin (K : Kernel 2) (n : ℕ) (l : Fin n → Fin 2) :
    magneticExtension K n (.inl ∘ l) = K n l := by
  simp [magneticExtension, Function.comp_def]
  rfl

theorem magneticExtension_tensor (K : Kernel 2) {l : Fin n → Fin 2 ⊕ Tensor}
    {i : Fin n} {A : Tensor} (hi : l i = .inr A) :
    magneticExtension K n l = 0 := by
  unfold magneticExtension
  exact ite_eq_left ⟨i, A, hi⟩

private theorem word_cases (l : Fin n → Fin 2 ⊕ Tensor) :
    (∃ v : Fin n → Fin 2, l = .inl ∘ v) ∨ ∃ i A, l i = .inr A := by
  by_cases h : ∃ i A, l i = .inr A
  · exact .inr h
  left
  refine ⟨Sum.elim id (fun _ => 0) ∘ l, ?_⟩
  funext i
  simp only [Function.comp_apply]
  cases he : l i with
  | inl _ => rfl
  | inr A => exact (h ⟨i, A, he⟩).elim

/-- A vanishing numerator gives a zero observable in every reference tensor
slot. The magnetic normalization and all magnetic readings are unchanged. -/
private theorem reference_zero (D : Calibration) (hl : ∀ m, HasSpinKernelLimit ν z K m) :
    ReferenceValue ν 0 1 z D (magneticExtension K) := by
  intro m l x y hy hx
  rcases word_cases l with ⟨v, rfl⟩ | ⟨i, A, hi⟩
  · simp only [word_reference_spin, magneticExtension_spin]
    exact hl m v y hy _ integerMesh_vanishing x hx
  · rw [magneticExtension_tensor K hi]
    refine tendsto_const_nhds.congr fun k => ?_
    change 0 = _
    unfold Fixed.word
    symm
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun σ => Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi, referenceSlot, reading, readTensor, readPart, template, stress]

private def inactive : Calibration :=
  ⟨fun _ => 1, fun _ _ => 1, fun _ _ => 0, 1⟩

/-- Plane reflection positivity of the magnetic words on the same free state,
independent of the existence of any nonzero stress. -/
theorem magneticExtension_positive (hν : IsFreeBoundaryState betaChi ν)
    (hl : ∀ m, HasSpinKernelLimit ν z K m) : (magneticExtension K).IsReflectionPositive :=
  (reference_zero inactive hl).positive hν

theorem magneticExtension_primary (hk : Conformal K Δ) :
    (magneticExtension K).IsPrimary (fun _ => Δ) := by
  intro m l x hx
  rcases word_cases l with ⟨v, rfl⟩ | ⟨i, A, hi⟩
  · rw [magneticExtension_spin]
    refine ⟨?_, ?_⟩
    · intro Q b r hQ hr
      change magneticExtension K m (.inl ∘ v) _ = r ^ (-(∑ _ : Fin m, Δ)) * K m v x
      rw [magneticExtension_spin, (hk m v x hx).1 Q b r hQ hr]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, neg_mul]
    · intro hp
      change magneticExtension K m (.inl ∘ v) _ = _
      rw [magneticExtension_spin]
      exact (hk m v x hx).2 hp
  · rw [magneticExtension_tensor K hi]
    constructor
    · intro Q b r _ _
      rw [Pi.zero_apply, mul_zero]
      exact congrFun (magneticExtension_tensor K
        (l := ScalarStressKernel.transform Q ∘ l) (i := i)
        (A := Q * A * Q.transpose) (by rw [Function.comp_apply, hi]; rfl)) _
    · intro _
      let Q := QFTInfra.CFT.reflection (x i)
      rw [Pi.zero_apply, mul_zero]
      exact congrFun (magneticExtension_tensor K
        (l := fun j => ScalarStressKernel.transform (QFTInfra.CFT.reflection (x j)) (l j))
        (i := i) (A := Q * A * Q.transpose) (by rw [hi]; rfl)) _

/-- Smoothness of the pure scalar sector suffices because every remaining
word is identically zero. -/
theorem magneticExtension_smooth
    (hs : ∀ m v, ContDiffOn ℝ ∞ (K m v) {x | Function.Injective x})
    (m : ℕ) (l : Fin m → Fin 2 ⊕ Tensor) :
    ContDiffOn ℝ ∞ (magneticExtension K m l) {x | Function.Injective x} := by
  rcases word_cases l with ⟨v, rfl⟩ | ⟨i, A, hi⟩
  · rw [magneticExtension_spin]
    exact hs m v
  · rw [magneticExtension_tensor K hi]
    exact contDiffOn_const

/-- Reconstruction enters through the magnetic point limits and the original
scalar kernels. No assumption on a mixed kernel is used. -/
theorem magneticExtension_of_point_limits (hν : IsFreeBoundaryState betaChi ν)
    (hl : ∀ m, HasSpinKernelLimit ν z K m)
    (hs : ∀ m v, ContDiffOn ℝ ∞ (K m v) {x | Function.Injective x})
    (hk : Conformal K Δ) : (magneticExtension K).IsConformal (fun _ => Δ) := by
  have h := reference_zero inactive hl
  exact isConformal_of_polarized (magneticExtension_smooth hs) h.permutation
    (h.positive hν) (magneticExtension_primary hk) h.polarized

/-- The scalar part of the prescribed conformal limit is already a jointly
reflection-positive conformal kernel upon adjoining a zero tensor. -/
theorem magneticExtension_conformal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    (magneticExtension K).IsConformal (fun _ => Δ) :=
  magneticExtension_of_point_limits hν (spinKernelLimit_of_conformal hν hS h)
    (fun n l => (h.separated n l).1) h.primary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
