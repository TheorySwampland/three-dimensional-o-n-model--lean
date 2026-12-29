module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle.Definition
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two applications of finite Cauchy-Schwarz implement the four
equal Holder exponents. No division by the row prices is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle

open Real

variable {I : Type*} [Fintype I] {w : I → ℝ}

private theorem cauchy (hw : ∀ i, 0 ≤ w i) (f g : I → ℝ) :
    (∑ i, w i * (f i * g i))^2 ≤ (∑ i, w i * (f i)^2) * (∑ i, w i * (g i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(w i)*f i)
    (fun i => √(w i)*g i)
  have he (i : I) : √(w i)*f i*(√(w i)*g i) = w i * (f i*g i) := by
    rw [mul_mul_mul_comm,← sq,sq_sqrt (hw i)]
  simpa only [he,mul_pow,sq_sqrt (hw _)] using h

theorem four (hw : ∀ i, 0 ≤ w i) (f g h k : I → ℝ) :
    (∑ i, w i * ((f i * g i) * (h i * k i)))^4 ≤
      ((∑ i, w i * (f i)^4) * (∑ i, w i * (g i)^4)) *
        ((∑ i, w i * (h i)^4) * (∑ i, w i * (k i)^4)) := by
  have hu (x y : I → ℝ) :
      (∑ i, w i * (x i * y i)^2)^2 ≤ (∑ i, w i * (x i)^4) * (∑ i, w i * (y i)^4) := by
    simp only [mul_pow,show (4:ℕ) = 2*2 by norm_num,pow_mul]
    exact cauchy hw (fun i => x i ^ 2) (fun i => y i ^ 2)
  rw [show (4:ℕ) = 2*2 by norm_num, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (cauchy hw (fun i => f i*g i)
    (fun i => h i*k i)) 2).trans ?_
  rw [mul_pow]
  apply mul_le_mul (hu f g) (hu h k) (sq_nonneg _)
  exact (sq_nonneg _).trans (hu f g)

theorem root_cube {x : ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
  rw [← rpow_mul_natCast hx,show (1/3:ℝ)*(3:ℕ) = 1 by norm_num,rpow_one]

theorem root_four {x : ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^4 = x^(4/3:ℝ) := by
  rw [← rpow_mul_natCast hx,show (1/3:ℝ)*(4:ℕ) = 4/3 by norm_num]

theorem moment_cube {x : ℝ} (hx : 0 ≤ x) : (x^(4/3:ℝ))^3 = x^4 := by
  rw [← rpow_mul_natCast hx,show (4/3:ℝ)*(3:ℕ) = (4:ℕ) by norm_num,rpow_natCast]

variable {G H : I → I → ℝ} {A B : ℝ}

private theorem sum_le (hw : ∀ i, 0 ≤ w i) (hw' : (∑ i, w i) ≤ 1)
    (hg : Row w G A) (i : I) : (∑ j, w j * G i j) ≤ A := by
  let f := fun j => G i j ^ (1/3:ℝ)
  have hx : (∑ j, w j * (f j)^4) ≤ A^(4/3:ℝ) := by
    simp only [f,root_four (hg.entry _ _).1]
    exact hg.row i
  have hp : 0 ≤ ∑ j, w j * (f j)^4 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity)
  have he (j : I) : (f j * f j) * f j = G i j := by
    rw [← sq,← pow_succ]
    exact root_cube (hg.entry _ _).1
  have ht := four hw f f f (fun _ => 1)
  simp only [one_pow,mul_one,he] at ht
  refine le_of_pow_le_pow_left₀ (show (4:ℕ) ≠ 0 by norm_num) hg.nonneg (ht.trans ?_)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hp hw') (mul_nonneg hp hp)).trans ?_
  rw [← sq,← pow_succ]
  exact (pow_le_pow_left₀ hp hx 3).trans_eq (moment_cube hg.nonneg)

theorem pair_bound (hw : ∀ i, 0 ≤ w i) (hw' : (∑ i, w i) ≤ 1)
    (hg : Row w G A) : (∑ a, ∑ b, w a * w b * G a b) ≤ A := by
  simp only [mul_assoc,← Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le hw hw' hg i)
    (hw i)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hg.nonneg hw'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle
end
