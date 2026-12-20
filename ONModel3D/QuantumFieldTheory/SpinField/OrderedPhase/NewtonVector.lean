module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPolarization
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component

/-! Vector covariances follow from the scalar Newton pairings by
expanding each test in the coordinate basis. The same finite expansion
passes through the transverse projection and the Newton integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open MeasureTheory QFTInfra.Foundation
open Critical (RealTest projectTest componentTest componentTest_apply sum_component_project)
open scoped InnerProductSpace

variable {N : ℕ+} {μ : FieldLaw N}

private theorem integral_double_sum {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {ι : Type*} [Fintype ι] (T : ι → ι → X → ℝ) (hi : ∀ i j, Integrable (T i j) ν) :
    (∫ x, ∑ i, ∑ j, T i j x ∂ν) = ∑ i, ∑ j, ∫ x, T i j x ∂ν := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j

theorem integral_pair_of_direction
    (hi : ∀ (n : ℕ) (g : Fin n → SpinTest N),
      Integrable (fun ω : Field N => ∏ j, ω (g j)) μ.toMeasure)
    (A : SpinSpace N → SpinSpace N → ℝ)
    (hA : ∀ (b c : SpinSpace N) (f g : RealTest),
      (∫ ω, ω (directionTest b f) * ω (directionTest c g) ∂μ.toMeasure) = A b c * newtonPair f g)
    (f g : SpinTest N) :
    (∫ ω, ω f * ω g ∂μ.toMeasure) = ∑ i : Fin N, ∑ j : Fin N,
      A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        newtonPair (projectTest i f) (projectTest j g) := by
  let u (i : Fin N) := componentTest i (projectTest i f)
  let v (j : Fin N) := componentTest j (projectTest j g)
  have he (ω : Field N) : ω f * ω g = ∑ i, ∑ j, ω (u i) * ω (v j) := by
    rw [← Finset.sum_mul_sum,← map_sum,← map_sum]
    exact congrArg₂ (fun x y => ω x * ω y) (sum_component_project f).symm
      (sum_component_project g).symm
  simp only [he]
  rw [integral_double_sum (fun i j (ω : Field N) => ω (u i) * ω (v j))
    (fun i j => integrable_field_pair hi (u i) (v j))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    hA (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (projectTest i f) (projectTest j g)

theorem integral_transverseKernel_components (e : Spin N) (f g : SpinTest N) :
    (∫ p, transverseKernel e f g p) = ∑ i : Fin N, ∑ j : Fin N,
      ⟪transverse e (EuclideanSpace.single i 1),transverse e (EuclideanSpace.single j 1)⟫_ℝ *
        newtonPair (projectTest i f) (projectTest j g) := by
  let u (i : Fin N) := componentTest i (projectTest i f)
  let v (j : Fin N) := componentTest j (projectTest j g)
  have he (p : Point 2 × Point 2) :
      transverseKernel e f g p = ∑ i, ∑ j, transverseKernel e (u i) (v j) p := by
    conv_lhs => rw [← sum_component_project f,← sum_component_project g]
    simp only [transverseKernel_eq,map_sum,sum_apply,sum_inner]
    simp only [inner_sum,Finset.sum_div,u,v]
  simp only [he]
  rw [integral_double_sum (fun i j => transverseKernel e (u i) (v j))
    (fun i j => integrable_transverseKernel e (u i) (v j))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [newtonPair,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [transverseKernel_eq,transverseTest_apply,u,v,componentTest_apply,map_smul,
    real_inner_smul_left,real_inner_smul_right]
  ring

theorem transverse_pair_of_direction
    (hi : ∀ (n : ℕ) (g : Fin n → SpinTest N),
      Integrable (fun ω : Field N => ∏ j, ω (g j)) μ.toMeasure)
    (e : Spin N) (α : ℝ)
    (hA : ∀ (b c : SpinSpace N) (f g : RealTest),
      (∫ ω, ω (directionTest b f) * ω (directionTest c g) ∂μ.toMeasure) =
        α * ⟪transverse e b,transverse e c⟫_ℝ * newtonPair f g)
    (f g : SpinTest N) :
    (∫ ω, ω f * ω g ∂μ.toMeasure) = α * ∫ p, transverseKernel e f g p := by
  rw [integral_pair_of_direction hi (fun b c => α * ⟪transverse e b,transverse e c⟫_ℝ) hA,
    integral_transverseKernel_components]
  simp only [Finset.mul_sum,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
