module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Field

/-! The real-field inequality summed against a nonnegative source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset Function MeasureTheory Filter Stiffness Stiffness.Predict Large.Wick Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {B : V → Matrix (Fin N) (Fin N) ℝ}

variable {d : V → ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
  {G : V × Fin N → V × Fin N → ℝ}

variable {f g : (V → SpinSpace N) → ℝ} {w : V → ℝ} {b : Fin N}


variable (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
include hJ hJ0

theorem axis_le (hg : Admissible g) (b : Fin N) (i j : V) :
    mass J h g 1 * (mass J h (fun y => g y * y i b * y j b) 1 - through J h g i j 1) ≤
      mass J h (fun y => g y * y i b) 1 * mass J h (fun y => g y * y j b) 1 := by
  obtain ⟨C,B,u,hB,hu⟩ := hg
  let v : Fin N → ℝ := Pi.single b (1:ℝ)
  have hv : ∑ k, v k ^ 2 ≤ 1 := by simp [v,Pi.single_apply,ite_pow]
  have he (y : SpinSpace N) : dot v y = y b := by simp [dot,v,Pi.single_apply]
  have h1 := shell_covariance_le (h := h+u) hJ hJ0 hB (ρ := 1)
    (by simp) i j hv hv
  have h2 := mass_shift (J := J) (h := h) hu (fun _ => 1) 1
  simp only [mul_one,weighted_one] at h2
  have h3 (f : (V → SpinSpace N) → ℝ) :
      mass J h (fun y => g y * f y) 1 = C * weighted J (h+u) (weight B) f 1 :=
    mass_shift hu f 1
  simp only [he] at h1
  simp only [h2, mul_assoc (g _) _ _,h3,through_shift hu]
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg C)]

theorem variance_le (hg : Admissible g) (hc : Continuous g) (b : Fin N)
    (hw : ∀ i, 0 ≤ w i) :
    mass J h g 1 * defect J h b w g ≤ (first J h b w g) ^ 2 := by
  rw [defect_eq hc,first_eq hc,sq,sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm,mul_left_comm (mass J h (fun y => g y * y i b) 1)]
  exact mul_le_mul_of_nonneg_left (axis_le hJ hJ0 hg b i j) (hw j)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
