module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Panel
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Extend real chart matrices to the formal coefficients. Equality with a projected vector may be tested after any real linear functional on the coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group

open Matrix
open scoped Classical

variable {ι κ J : Type} [Fintype κ] [Fintype ι] [CommRing J] [Algebra ℝ J]

def coeff (J : Type) [CommRing J] [Algebra ℝ J] (T : (κ → ℝ) →L[ℝ] ι → ℝ) : Matrix ι κ J :=
  Matrix.of fun i j => algebraMap ℝ J (Flow.entry i j T)

theorem coeff_apply (T : (κ → ℝ) →L[ℝ] ι → ℝ) (x : κ → J) (i : ι) :
    (coeff J T *ᵥ x) i = ∑ j, algebraMap ℝ J (Flow.entry i j T) * x j := rfl

theorem coeff_test (T : (κ → ℝ) →L[ℝ] ι → ℝ) (x : κ → J) (l : J →ₗ[ℝ] ℝ) :
    l ∘ (coeff J T *ᵥ x) = T (l ∘ x) := by
  funext i
  rw [Function.comp_apply,coeff_apply,map_sum,apply_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  rfl

theorem coeff_fixed (P : (κ → ℝ) →L[ℝ] ι → ℝ) (S : (ι → ℝ) →L[ℝ] κ → ℝ) (x : κ → J)
    (h : ∀ l : J →ₗ[ℝ] ℝ, S (P (l ∘ x)) = l ∘ x) :
    coeff J S *ᵥ (coeff J P *ᵥ x) = x := by
  funext i
  apply Module.eval_apply_injective ℝ
  apply LinearMap.ext
  intro l
  have he := coeff_test S (coeff J P *ᵥ x) l
  rw [coeff_test P x l,h] at he
  exact congrFun he i

theorem fill_coeff (T : (ι → ℝ) →L[ℝ] κ → ℝ) (x : κ → Space J) (v : ι → J) :
    fill x (coeff J T *ᵥ v) = ∑ i, v i •
      ∑ j, algebraMap ℝ J (Flow.entry j i T) • x j := by
  rw [fill_apply]
  simp only [coeff_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group
end
