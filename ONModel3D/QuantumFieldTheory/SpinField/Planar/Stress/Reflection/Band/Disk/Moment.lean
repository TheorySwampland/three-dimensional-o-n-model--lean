module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Leg

/-!
# The moment recurrence on the spin circle

Apply the tangential divergence identity to a monomial with one extra
factor along the chosen direction. Both exponents are arbitrary.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open MeasureTheory StatisticalMechanics

namespace Disk

open scoped InnerProductSpace

variable {i j : Fin 2}

private def deriv (i j : Fin 2) (n m : ℕ) (x : SpinSpace 2) : SpinSpace 2 →L[ℝ] ℝ :=
  let L : SpinSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj i
  let M : SpinSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj j
  (L x)^(n+1) • ((m • (M x)^(m-1)) • M) +
    (M x)^m • (((n+1) • (L x)^n) • L)

private theorem hasDeriv (i j : Fin 2) (n m : ℕ) (x : SpinSpace 2) :
    HasFDerivAt (fun y : SpinSpace 2 => (y i)^(n+1) * (y j)^m) (deriv i j n m x) x := by
  let L : SpinSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj i
  let M : SpinSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((L.hasFDerivAt (x := x)).pow (n+1)).mul ((M.hasFDerivAt (x := x)).pow m)

private theorem continuous_deriv (i j : Fin 2) (n m : ℕ) : Continuous (deriv i j n m) := by
  unfold deriv
  simp only [nsmul_eq_mul]
  fun_prop

private theorem deriv_apply (i j : Fin 2) (n m : ℕ) (x y : SpinSpace 2) :
    deriv i j n m x y =
      (x i)^(n+1) * (m * (x j)^(m-1) * y j) +
      (x j)^m * (((n : ℝ)+1) * (x i)^n * y i) := by
  simp only [deriv, add_apply, smul_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rfl

private theorem deriv_self (i j : Fin 2) (n m : ℕ) (x : SpinSpace 2) :
    deriv i j n m x x = ((n : ℝ) + 1 + m) * ((x i)^(n+1) * (x j)^m) := by
  rw [deriv_apply]
  cases m with
  | zero => simp only [Nat.cast_zero, zero_mul]; ring
  | succ m =>
    rw [Nat.add_sub_cancel]
    ring

private theorem deriv_direction (hij : i ≠ j) (n m : ℕ) (x : SpinSpace 2) :
    deriv i j n m x (EuclideanSpace.single i 1) =
      ((n : ℝ)+1) * ((x i)^n * (x j)^m) := by
  rw [deriv_apply]
  have he : (EuclideanSpace.single i 1 : SpinSpace 2) j = 0 := PiLp.single_eq_of_ne _ hij.symm _
  have he' : (EuclideanSpace.single i 1 : SpinSpace 2) i = 1 := PiLp.single_eq_same _ _ _
  rw [he, he']
  ring

def moment (i j : Fin 2) (n m : ℕ) : ℝ :=
  ∫ σ : Spin 2, (σ.val i)^n * (σ.val j)^m ∂sphereLaw 2

theorem recurrence (hij : i ≠ j) (n m : ℕ) :
    ((n : ℝ) + m + 2) * moment i j (n + 2) m =
      ((n : ℝ) + 1) * moment i j n m := by
  have h := Stiffness.Predict.integral_tangent (N := 2) (EuclideanSpace.single i 1)
    (hasDeriv i j n m) (continuous_deriv i j n m)
  have h₁ (x : SpinSpace 2) : x i * ((x i)^(n+1) * (x j)^m) =
      (x i)^(n+2) * (x j)^m := by ring
  have h₂ (x : SpinSpace 2) : x i * deriv i j n m x x =
      ((n : ℝ) + 1 + m) * ((x i)^(n+2) * (x j)^m) := by
    rw [deriv_self, mul_left_comm, h₁]
  have h₀ (x : SpinSpace 2) : ⟪(EuclideanSpace.single i 1 : SpinSpace 2), x⟫_ℝ = x i := by
    simpa only [map_one, one_mul] using! EuclideanSpace.inner_single_left i (1 : ℝ) x
  simp only [h₀, h₂, h₁,
    deriv_direction hij, integral_const_mul] at h
  unfold moment
  rw [show ((2 : ℕ+) : ℝ) = 2 by norm_num] at h
  linarith only [h]

end Disk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
