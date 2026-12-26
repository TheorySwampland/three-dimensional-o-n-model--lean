module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Form
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Local

/-! Apply reflection positivity to one finite linear combination of
local spin observables and expand the resulting Hermitian form. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise

open MeasureTheory NonGaussian Scaling.Collision
open scoped ComplexConjugate

variable {ν : State} {l : ℕ} {F : Fin l → SpinConfiguration 2 → ℂ}

private theorem matrix_eq (ν : State) (hf : ∀ i, Local (F i)) (c : Fin l → ℂ) :
    (∫ σ, conj (∑ i, c i * F i (flip σ)) * (∑ j, c j * F j σ) ∂ν.toMeasure) =
      ∑ i, ∑ j, conj (c i) * c j * (∫ σ, conj (F i (flip σ)) * F j σ ∂ν.toMeasure) := by
  have hc : Continuous flip := Replica.Reflect.continuous_flip 0 0
  have hi (i j : Fin l) : Integrable
      (fun σ => conj (c i) * c j * (conj (F i (flip σ)) * F j σ)) ν.toMeasure :=
    (continuous_const.mul ((Complex.continuous_conj.comp ((hf i).1.comp hc)).mul
      (hf j).1)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ : SpinConfiguration 2) :
      conj (∑ i, c i * F i (flip σ)) * (∑ j, c j * F j σ) =
        ∑ i, ∑ j, conj (c i) * c j * (conj (F i (flip σ)) * F j σ) := by
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_mul_mul_comm]
  simp only [he, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j),
    integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul]

theorem matrix (hν : IsFreeBoundaryState betaChi ν) (hf : ∀ i, Local (F i)) (c : Fin l → ℂ) :
    let s := ∑ i, ∑ j, conj (c i) * c j * (∫ σ, conj (F i (flip σ)) * F j σ ∂ν.toMeasure)
    s.im = 0 ∧ 0 ≤ s.re := by
  rw [← matrix_eq ν hf c]
  exact form hν (local_sum hf c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise
