module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Lower
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.UnitFeature
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Rotation

/-! The generator of a single coordinate monomial, embedding/polynomial.md,
lines 33–51. Its matrix element gives the difference of the two readings
times the truncated kernel. The bound on feature vectors is uniform in M. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open QuantumFieldTheory.SpinField.Critical.Tail
open scoped InnerProductSpace

variable {J X : Type} [TopologicalSpace X] {β : ℝ} {d : ℕ}

def vector (β : ℝ) (c : J → C(X,ℝ)) (M : ℕ) (x : X) : EuclideanSpace ℝ (Layer.Index J M) :=
  WithLp.toLp 2 (Layer.feature β c M x)

@[simp] theorem vector_apply (β : ℝ) (c : J → C(X,ℝ)) (M : ℕ) (x : X) (w : Layer.Index J M) :
    vector β c M x w = Layer.feature β c M x w := rfl

theorem continuous_vector (β : ℝ) (c : J → C(X,ℝ)) (M : ℕ) :
    Continuous (vector β c M) :=
  (PiLp.continuous_toLp 2 (fun _ : Layer.Index J M => ℝ)).comp (Layer.continuous_feature β c M)

variable [Fintype J]

def monomialGenerator (β : ℝ) (p : Fin d → J) (M : ℕ) :
    Generator (EuclideanSpace ℝ (Layer.Index J (M+d))) where
  op := lower β p M - ContinuousLinearMap.adjoint (lower β p M)
  skew x y := by
    rw [sub_apply,sub_apply,inner_sub_left,inner_sub_right,
      ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right,neg_sub]

theorem monomialGenerator_apply (β : ℝ) (p : Fin d → J) (M : ℕ)
    (x : EuclideanSpace ℝ (Layer.Index J (M+d))) :
    (monomialGenerator β p M).op x =
      lower β p M x - ContinuousLinearMap.adjoint (lower β p M) x := rfl

section Kernel

variable [CompactSpace X]

theorem inner_vector (hβ : 0 < β) (c : J → C(X,ℝ)) (M : ℕ) (x y : X) :
    ⟪vector β c M x,vector β c M y⟫_ℝ = Layer.partialKernel β c M x y := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,
    Layer.partialKernel_apply hβ]
  rfl

theorem lower_inner_vector (hβ : 0 < β) (c : J → C(X,ℝ)) (p : Fin d → J) (M : ℕ) (x y : X) :
    ⟪lower β p M (vector β c (M+d) x),vector β c (M+d) y⟫_ℝ =
      (∏ k, c (p k) x) * Layer.partialKernel β c M x y := by
  rw [lower_inner,Layer.partialKernel_apply hβ,dotProduct,Finset.mul_sum]
  simp only [vector_apply,ratio_mul_feature_prefix hβ,feature_includeWord,mul_assoc]

theorem monomialGenerator_inner (hβ : 0 < β) (c : J → C(X,ℝ)) (p : Fin d → J)
    (M : ℕ) (x y : X) :
    ⟪(monomialGenerator β p M).op (vector β c (M+d) x),vector β c (M+d) y⟫_ℝ =
      ((∏ k, c (p k) x) - ∏ k, c (p k) y) * Layer.partialKernel β c M x y := by
  rw [monomialGenerator_apply,inner_sub_left,ContinuousLinearMap.adjoint_inner_left,
    real_inner_comm (lower β p M (vector β c (M+d) y)),lower_inner_vector hβ,
    lower_inner_vector hβ,← inner_vector hβ c M y x,real_inner_comm (vector β c M x),
    inner_vector hβ,sub_mul]

end Kernel

theorem monomialGenerator_norm_le (hβ : 0 < β) (c : J → C(X,ℝ))
    (hc : ∀ x, ∑ j, (c j x)^2 = 1) (p : Fin d → J) (M : ℕ) (x : X) :
    ‖(monomialGenerator β p M).op (vector β c (M+d) x)‖ ≤
      Real.sqrt (Real.exp β) +
        Real.sqrt (∑' n : ℕ, (Layer.coefficient β n ^ 2 / Layer.coefficient β (n+d))^2) := by
  rw [monomialGenerator_apply]
  refine (norm_sub_le _ _).trans
    (add_le_add (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_))
  · rw [lower_norm_sq]
    simp only [vector_apply,ratio_mul_feature_prefix hβ,mul_pow,← Finset.mul_sum]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ((sq_le_one_iff_abs_le_one _).mpr (abs_monomial_le_one c hc p x))).trans
        (feature_sq_sum_le hβ c hc M x)
  · rw [adjoint_norm_sq]
    simp only [vector_apply,feature_includeWord]
    exact up_feature_sq_sum_le hβ c hc M x d

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
end
