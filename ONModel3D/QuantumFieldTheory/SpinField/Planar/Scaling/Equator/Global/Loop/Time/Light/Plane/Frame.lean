module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A contractive comparison of two orthogonal event tables

Zero-mass cells may occur on either side. No positive lower bound for
the cell probabilities is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open scoped InnerProductSpace ComplexConjugate

variable {H E J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype J]

def direction (x : H) : H := (‖x‖ : ℂ)⁻¹ • x

theorem direction_bound (x : H) : ‖direction x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [direction,h]
  rw [direction,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem direction_scale (x : H) : (‖x‖ : ℂ) • direction x = x := by
  by_cases h : x = 0
  · simp [h]
  exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)) x

theorem direction_self (x : H) : ⟪direction x,x⟫_ℂ = (‖x‖ : ℂ) := by
  by_cases h : x = 0
  · simp [direction,h]
  rw [direction,inner_smul_left,inner_self_eq_norm_sq_to_K,map_inv₀,Complex.conj_ofReal,
    sq,← mul_assoc]
  change (‖x‖ : ℂ)⁻¹ * (‖x‖ : ℂ) * (‖x‖ : ℂ) = _
  rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)),one_mul]

def frame (v : J → H) : EuclideanSpace ℂ J →L[ℂ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ∑ j, x j • direction (v j)
      map_add' := fun x y => by simp [add_smul,Finset.sum_add_distrib]
      map_smul' := fun z x => by simp [Finset.smul_sum,smul_smul] }

theorem frame_apply (v : J → H) (x : EuclideanSpace ℂ J) :
    frame v x = ∑ j, x j • direction (v j) := rfl

theorem frame_bound {v : J → H} (h : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0) :
    ‖frame v‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← inner_self_eq_norm_sq (𝕜 := ℂ),
    frame_apply,sum_inner,EuclideanSpace.norm_sq_eq,RCLike.re_eq_complex_re,Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [inner_sum,Finset.sum_eq_single i]
  · rw [← RCLike.re_eq_complex_re,inner_self_eq_norm_sq,norm_smul]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_of_le_one_right (norm_nonneg _) (direction_bound _)) _
  · intro j _ hji
    simp only [direction,inner_smul_left,inner_smul_right,h i j hji.symm,mul_zero]
  · simp

variable [CompleteSpace H]

theorem frame_coeff (v : J → H) (x : H) (i : J) :
    (frame v).adjoint x i = ⟪direction (v i),x⟫_ℂ := by
  classical
  have he := ContinuousLinearMap.adjoint_inner_right (frame v)
    (EuclideanSpace.single i (1:ℂ)) x
  simpa [frame_apply,EuclideanSpace.inner_single_left,ite_smul] using he

def align (u : J → H) (v : J → E) : H →L[ℂ] E :=
  (frame v).comp (frame u).adjoint

theorem align_bound {u : J → H} {v : J → E}
    (hu : ∀ i j, i ≠ j → ⟪u i,u j⟫_ℂ = 0)
    (hv : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0) : ‖align u v‖ ≤ 1 := by
  refine ((frame v).opNorm_comp_le (frame u).adjoint).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact (mul_le_of_le_one_right (norm_nonneg _) (frame_bound hu)).trans (frame_bound hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
