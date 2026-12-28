module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Reflection.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Polarized
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Linear

/-! Algebra in one matrix argument at a fixed lattice spacing and
a fixed physical width. Both the scalar product and the tensor tests
are left in the prescribed normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Polarization

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open ScalarStressKernel
open Fixed Fixed.Construction
open Fixed.Shell.Visitor (physical width ratio)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {Δ B r : ℝ} {m n : ℕ}

open Splitting

private theorem symmetric_linear : IsLinearMap ℝ symmetricPart := by
  constructor
  · intro A D
    simp only [symmetricPart, Matrix.transpose_add, smul_add]
    abel
  · intro d A
    simp only [symmetricPart, Matrix.transpose_smul, ← smul_add, smul_comm (1 / 2 : ℝ) d]

private theorem symmetric_transpose (A : Tensor) : symmetricPart A.transpose = symmetricPart A := by
  simp only [symmetricPart, Matrix.transpose_transpose, add_comm]

private theorem symmetric_one : symmetricPart (1 : Tensor) = 1 := by
  rw [symmetricPart, Matrix.transpose_one, ← two_smul ℝ, smul_smul]
  norm_num

variable (z Δ B r) (k : ℕ)

theorem factor_linear (x : Site) (σ : SpinConfiguration 2) :
    IsLinearMap ℝ (fun A : Tensor => factor z Δ B r k (.inr A) x σ) := by
  constructor
  · intro A D
    simp only [factor, physical, stress, symmetric_linear.map_add, weight_add, add_mul,
      Finset.sum_add_distrib, mul_add]
  · intro c A
    simp only [factor, physical, stress, symmetric_linear.map_smul, weight_smul,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring

variable (l : Fin n → Fin 2 ⊕ Tensor) (x : Fin n → Site) (i : Fin n)

private def term (A : Tensor) (σ : SpinConfiguration 2) : ℝ :=
  ∏ j, factor z Δ B r k (Function.update l i (.inr A) j) (x j) σ

private theorem term_split (A : Tensor) (σ : SpinConfiguration 2) :
    term z Δ B r k l x i A σ =
      factor z Δ B r k (.inr A) (x i) σ *
        ∏ j ∈ Finset.univ.erase i, factor z Δ B r k (l j) (x j) σ := by
  rw [term, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  apply congrArg (_ * ·)
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem term_integrable (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Tensor) :
    Integrable (term z Δ B r k l x i A) ν.toMeasure := by
  have hc : Continuous (term z Δ B r k l x i A) :=
    continuous_finsetProd _ fun _ _ => Reflection.factor_continuous ..
  exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem product_linear (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    IsLinearMap ℝ (fun A : Tensor => product ν z Δ B r k (Function.update l i (.inr A)) x) := by
  change IsLinearMap ℝ (fun A : Tensor => ∫ σ, term z Δ B r k l x i A σ ∂ν.toMeasure)
  constructor
  · intro A D
    rw [← integral_add (term_integrable z Δ B r k l x i ν A)
      (term_integrable z Δ B r k l x i ν D)]
    apply integral_congr_ae
    filter_upwards with σ
    rw [term_split, term_split, term_split, (factor_linear z Δ B r k (x i) σ).map_add, add_mul]
  · intro c A
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with σ
    rw [term_split, term_split, (factor_linear z Δ B r k (x i) σ).map_smul, smul_mul_assoc]

theorem product_transpose (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Tensor) :
    product ν z Δ B r k (Function.update l i (.inr A.transpose)) x =
      product ν z Δ B r k (Function.update l i (.inr A)) x := by
  apply integral_congr_ae
  filter_upwards with σ
  change term z Δ B r k l x i A.transpose σ = term z Δ B r k l x i A σ
  rw [term_split, term_split]
  simp only [factor, symmetric_transpose]

theorem product_trace (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    product ν z Δ B r k (Function.update l i (.inr 1)) x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with σ
  change term z Δ B r k l x i 1 σ = 0
  rw [term_split]
  simp [factor, symmetric_one, physical, stress]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Polarization
end
