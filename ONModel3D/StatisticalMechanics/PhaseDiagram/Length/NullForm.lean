module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Zonal

/-! The complex-valued real-linear form in embedding/charge-axis.md, line 59.
Orthogonal rows have equal squared norm and zero cross term, so the
sum of ordinary complex squares vanishes in every orthonormal frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

def circleForm (i j : Fin N) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    SpinSpace N →ₗ[ℝ] ℂ where
  toFun x := (U x i : ℂ) + Complex.I * (U x j : ℂ)
  map_add' x y := by simp [mul_add,add_add_add_comm]
  map_smul' t x := by simp [Complex.real_smul,mul_left_comm]

theorem circleForm_apply (i j : Fin N) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (x : SpinSpace N) :
    circleForm i j U x = (U x i : ℂ) + Complex.I * (U x j : ℂ) := rfl

theorem continuous_circleForm (i j : Fin N) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    Continuous (circleForm i j U) :=
  (circleForm i j U).continuous_of_finiteDimensional

theorem circleForm_trans (i j : Fin N) (U V : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (x : SpinSpace N) : circleForm i j (U.trans V) x = circleForm i j V (U x) := rfl

theorem harmonic_apply_isometry (i j : Fin N) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (l : ℕ) (x : SpinSpace N) : harmonic i j l (U x) = ((circleForm i j U x)^l).re := rfl

private theorem sum_pole_products (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (i j : Fin N) :
    (∑ k, U (pole k) i * U (pole k) j) = if i = j then 1 else 0 := by
  have he (k r : Fin N) : U (pole k) r = U.symm (pole r) k := by
    rw [← inner_pole r,real_inner_comm,U.inner_map_eq_flip,inner_pole]
  have h := U.symm.inner_map_map (pole j) (pole i)
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,inner_pole,pole_apply] at h
  simpa only [he,star_trivial,eq_comm (a := j) (b := i)] using h

theorem sum_circleForm_sq (hij : i ≠ j) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    (∑ k : Fin N, (circleForm i j U (pole k))^2) = 0 := by
  have he (x y : ℝ) : ((x : ℂ) + Complex.I * (y : ℂ))^2 =
      ((x*x : ℝ) : ℂ) - ((y*y : ℝ) : ℂ) + 2 * Complex.I * ((x*y : ℝ) : ℂ) := by
    rw [add_sq,mul_pow,Complex.I_sq]
    simp only [Complex.ofReal_mul]
    ring
  simp only [circleForm_apply,he,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Complex.ofReal_sum,sum_pole_products]
  simp [hij]

theorem sum_circleForm_sq_map (hij : i ≠ j) (U V : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    (∑ k : Fin N, (circleForm i j U (V (pole k)))^2) = 0 :=
  sum_circleForm_sq hij (V.trans U)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
