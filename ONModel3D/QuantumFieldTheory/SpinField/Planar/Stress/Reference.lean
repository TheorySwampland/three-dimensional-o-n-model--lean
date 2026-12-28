module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Split

public import NonzeroQFT.EuclideanCutoff

/-! # A fixed reference reading on the reciprocal integer mesh -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite norm_latticePoint_translationSite_sub_le)

/-- Cell representative for a continuum center. -/
def meshSite (k : ℕ) (y : Point 2) : Site := translationSite (integerMesh k).val y

theorem tendsto_meshSite (y : Point 2) :
    Tendsto (fun k => position (integerMesh k) (meshSite k y)) atTop (𝓝 y) := by
  apply tendsto_sub_nhds_zero_iff.mp
  exact squeeze_zero_norm (fun k =>
    norm_latticePoint_translationSite_sub_le (integerMesh k).property y) integerMesh_vanishing

theorem tendsto_meshConfig {n : ℕ} (y : Config 2 n) :
    Tendsto (fun k => position (integerMesh k) ∘ (meshSite k ∘ y)) atTop (𝓝 y) :=
  tendsto_pi_nhds.mpr fun i => tendsto_meshSite (y i)

def referenceSlot : Fin 2 ⊕ Tensor → Slot
  | .inl i => .spin i
  | .inr A => .tensor (Splitting.symmetricPart A) (fun _ => .reference)

theorem allowed_referenceSlot (D : Calibration) (a : ℕ → Spacing) (l : Fin 2 ⊕ Tensor) :
    Allowed D a (referenceSlot l) := by
  cases l with
  | inl _ => trivial
  | inr A => exact ⟨Splitting.symmetricPart_symm A, fun _ => trivial⟩

theorem coefficient_referenceSlot (D : Calibration) (l : Fin 2 ⊕ Tensor) :
    coefficient D (referenceSlot l) = 1 := by
  cases l <;> rfl

/-- Convergence of the reference words at moving, mutually separated centers. -/
def ReferenceValue (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (x : ℕ → Fin n → Site) (y : Config 2 n),
    Function.Injective y → Tendsto (fun k => position (integerMesh k) ∘ x k) atTop (𝓝 y) →
      Tendsto (fun k => word ν Δ B z D (integerMesh k) k (referenceSlot ∘ l) (x k)) atTop
        (𝓝 (G n l y))

theorem ReferenceValue.at_mesh (h : ReferenceValue ν Δ B z D G) {n : ℕ}
    (l : Fin n → Fin 2 ⊕ Tensor) {y : Config 2 n} (hy : Function.Injective y) :
    Tendsto (fun k => word ν Δ B z D (integerMesh k) k (referenceSlot ∘ l) (meshSite k ∘ y))
      atTop (𝓝 (G n l y)) :=
  h n l _ y hy (tendsto_meshConfig y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
