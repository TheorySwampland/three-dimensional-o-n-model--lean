module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Polarized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Criterion

/-! # Algebraic properties inherited from lattice reference words -/

public section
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

open QFTInfra.Lattice.MaximalCorrelation (translate)
open Splitting
variable {n : ℕ} {y : Config 2 n}

theorem ReferenceValue.permutation (h : ReferenceValue ν Δ B z D G)
    (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (hy : Function.Injective y)
    (π : Equiv.Perm (Fin n)) : G n (l ∘ π) (y ∘ π) = G n l y := by
  refine tendsto_nhds_unique (h.at_mesh (l ∘ π) (hy.comp π.injective)) ?_
  apply (h.at_mesh l hy).congr
  intro k
  unfold word
  apply integral_congr_ae
  exact Eventually.of_forall fun σ => (Equiv.prod_comp π fun i =>
    reading Δ B z D (integerMesh k) k (referenceSlot (l i))
      (translate (meshSite k (y i)) σ)).symm

private theorem symm_linear : IsLinearMap ℝ symmetricPart := by
  constructor
  · intro A C
    simp only [symmetricPart, Matrix.transpose_add, smul_add]
    abel
  · intro r A
    simp only [symmetricPart, Matrix.transpose_smul, ← smul_add, smul_comm (1 / 2 : ℝ) r]

private theorem symm_transpose (A : Tensor) : symmetricPart A.transpose = symmetricPart A := by
  simp only [symmetricPart, Matrix.transpose_transpose, add_comm]

theorem symmetricPart_of_symm {A : Tensor} (h : A.IsSymm) : symmetricPart A = A := by
  rw [symmetricPart, h.eq, ← two_smul ℝ, smul_smul]
  norm_num

private theorem ref_trace (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (k : ℕ) : reading Δ B z D (integerMesh k) k (referenceSlot (.inr 1)) = 0 := by
  funext σ
  simp [referenceSlot, symmetricPart_of_symm Matrix.isSymm_one, reading, readTensor,
    readPart, component, template, stress, weight_one]

namespace ReferenceValue

variable (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (l : Fin n → Fin 2 ⊕ Tensor) (x : Fin n → Site) (k : ℕ) (i : Fin n)

private def term (A : Tensor) (σ : SpinConfiguration 2) : ℝ :=
  ∏ j, reading Δ B z D (integerMesh k) k
    (referenceSlot (Function.update l i (.inr A) j)) (translate (x j) σ)

private theorem term_factor (A : Tensor) (σ : SpinConfiguration 2) :
    term Δ B z D l x k i A σ =
      readTensorLinear Δ B z D (integerMesh k) k (fun _ => .reference) (symmetricPart A)
        (translate (x i) σ) *
        ∏ j ∈ Finset.univ.erase i, reading Δ B z D (integerMesh k) k
          (referenceSlot (l j)) (translate (x j) σ) := by
  rw [term, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  apply congrArg (_ * ·)
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem term_integrable (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Tensor) :
    Integrable (term Δ B z D l x k i A) ν.toMeasure :=
  integrable_word_product ν Δ B z
    (s := referenceSlot ∘ Function.update l i (.inr A))
    (fun _ => allowed_referenceSlot D integerMesh _) k x

private theorem word_linear (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    IsLinearMap ℝ (fun A : Tensor => ∫ σ, term Δ B z D l x k i A σ ∂ν.toMeasure) := by
  constructor
  · intro A C
    rw [← integral_add (term_integrable Δ B z D l x k i ν A)
      (term_integrable Δ B z D l x k i ν C)]
    apply integral_congr_ae
    refine Eventually.of_forall fun σ => ?_
    simp only [term_factor, symm_linear.map_add, map_add, Pi.add_apply, add_mul]
  · intro r A
    rw [← integral_smul]
    apply integral_congr_ae
    refine Eventually.of_forall fun σ => ?_
    simp only [term_factor, symm_linear.map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

variable {Δ B z D}

theorem polarized (h : ReferenceValue ν Δ B z D G) : IsPolarized G := by
  intro m u y hy j
  dsimp only
  rw [Function.update_eq_self]
  let F (A : Tensor) (k : ℕ) := ∫ σ, term Δ B z D u (meshSite k ∘ y) k j A σ ∂ν.toMeasure
  have hF (A : Tensor) : Tendsto (F A) atTop (𝓝 (G m (Function.update u j (.inr A)) y)) :=
    h.at_mesh (Function.update u j (.inr A)) hy
  have hL (k) : IsLinearMap ℝ (fun A => F A k) :=
    word_linear Δ B z D u _ k j ν
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro A C
    exact tendsto_nhds_unique (hF (A+C)) (((hF A).add (hF C)).congr fun k =>
      ((hL k).map_add A C).symm)
  · intro r A
    exact tendsto_nhds_unique (hF (r • A)) (((hF A).const_smul r).congr fun k =>
      ((hL k).map_smul r A).symm)
  · intro A
    refine tendsto_nhds_unique (hF A.transpose) ((hF A).congr fun k => ?_)
    simp only [F, term_factor, symm_transpose]
  · refine tendsto_nhds_unique (hF 1) (tendsto_const_nhds.congr fun k => ?_)
    have he (σ) : term Δ B z D u (meshSite k ∘ y) k j 1 σ = 0 := by
      unfold term
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [Function.update_self, ref_trace]
      rfl
    simp [F, he]

end ReferenceValue

/-- On a pure spin word the fixed reference construction has exactly
one magnetic unit per site. -/
theorem word_reference_spin (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (a : Spacing) (k : ℕ)
    (l : Fin n → Fin 2) (x : Fin n → Site) :
    word ν Δ B z D a k (referenceSlot ∘ .inl ∘ l) x =
      (z a).val ^ n * spinMoment ν l x := by
  simp only [word, spinMoment, Function.comp_apply, referenceSlot, reading,
    translate, add_zero, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, integral_const_mul]

theorem ReferenceValue.magnetization (h : ReferenceValue ν Δ B z D G)
    (hm : ∀ n, HasSpinKernelLimit ν z K n) (n : ℕ)
    (l : Fin n → Fin 2) (y : Config 2 n) (hy : Function.Injective y) :
    G n (.inl ∘ l) y = K n l y := by
  refine tendsto_nhds_unique (h.at_mesh (.inl ∘ l) hy) ?_
  simp only [word_reference_spin]
  exact hm n l y hy integerMesh integerMesh_vanishing _ (tendsto_meshConfig y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
