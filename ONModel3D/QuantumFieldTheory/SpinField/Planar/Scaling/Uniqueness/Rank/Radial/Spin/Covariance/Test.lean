module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Covariance.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component

/-! # Expansion of each rotated real spin test in the coordinate frame -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin

open Critical QFTInfra.Foundation

variable {N : ℕ+} {m n : ℕ}

def push (V : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) : SpinTest N →L[ℝ] SpinTest N :=
  SchwartzMap.postcompCLM V.toContinuousLinearEquiv.toContinuousLinearMap

theorem push_component (V : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (i : Fin N) (f : RealTest) :
    push V (componentTest i f) =
      ∑ j, (V (EuclideanSpace.single i 1)) j • componentTest (N := N) j f := by
  rw [← sum_component_project (push V (componentTest i f))]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply SchwartzMap.ext
  intro x
  change (V (f x • EuclideanSpace.single i 1)) j • EuclideanSpace.single j (1 : ℝ) =
    (V (EuclideanSpace.single i 1)) j • (f x • EuclideanSpace.single j (1 : ℝ))
  rw [map_smul,PiLp.smul_apply,smul_eq_mul,smul_smul,mul_comm]

variable (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)

def product (ω : Field 2) (i : Fin m → Fin 2) (f : Fin m → RealTest) : ℝ :=
  ∏ k, ω (componentTest (i k) (f k))

theorem product_append (ω : Field 2) (i : Fin m → Fin 2) (j : Fin n → Fin 2)
    (f : Fin (m+n) → RealTest) :
    product ω (Fin.append i j) f =
      product ω i (f ∘ Fin.castAdd n) * product ω j (f ∘ Fin.natAdd m) := by
  simp only [product,Fin.prod_univ_add,Fin.append_left,Fin.append_right,Function.comp_apply]

theorem product_push (ω : Field 2) (i : Fin m → Fin 2) (f : Fin m → RealTest) :
    product (ω.comp (push U)) i f =
      ∑ i' : Fin m → Fin 2, coefficient U i i' * product ω i' f := by
  have hp (a : Fin 2) (g : RealTest) : push U (componentTest a g) =
      ∑ b : Fin 2, (U (EuclideanSpace.single a 1)) b • componentTest (N := 2) b g :=
    push_component U a g
  simp only [product,ContinuousLinearMap.comp_apply,hp,map_sum,map_smul,smul_eq_mul]
  rw [Fintype.prod_sum]
  simp only [coefficient,Finset.prod_mul_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin
end
