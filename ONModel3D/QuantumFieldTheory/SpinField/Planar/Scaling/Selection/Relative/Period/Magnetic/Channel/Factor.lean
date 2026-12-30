module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A character of the signals factors into a product over sites.
Its first term is linear in the two marks. The quadratic remainder
bound is global in the size of the signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Phase

open Finset

private theorem quadratic (t : ℝ) :
    ‖Complex.exp (Complex.I * t) - 1 - Complex.I * t‖ ≤ 3 * |t|^2 := by
  have he : ‖Complex.I * t‖ = |t| := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases ht : |t| ≤ 1
  · refine (Complex.norm_exp_sub_one_sub_id_le (he.trans_le ht)).trans ?_
    rw [he]
    exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [he,Complex.norm_exp_I_mul_ofReal,norm_one]
  nlinarith

variable {I A J : Type} [Fintype I] (color : I → Fin 2) (w u : I → ℝ)
    (mark : Fin 2 → A → ℝ) (κ : ℝ)

def slope (j : Fin 2) : ℂ :=
  ∑ l, if color l = j then Complex.I * Complex.ofReal (w l * u l) else 0

def axis (c : A) : ℝ := ∑ l, w l * u l * mark (color l) c

def remainder (c : A) : ℂ :=
  let z := Complex.I * Complex.ofReal (κ * axis color w u mark c)
  Complex.exp z - 1 - z

theorem vanishes (h : ∀ l, w l * u l = 0) :
    slope color w u = 0 ∧ remainder color w u mark κ = 0 := by
  constructor <;> funext j <;> simp [slope,remainder,axis,h]

variable {D : ℝ}

theorem slope_bound (hu : ∀ l, |u l| ≤ D) (j : Fin 2) :
    ‖slope color w u j‖ ≤ ∑ l, |w l| * D := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu l) (abs_nonneg _))
  split
  · rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  · rw [norm_zero]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem remainder_bound (hu : ∀ l, |u l| ≤ D) (hm : ∀ j c, |mark j c| ≤ 1) (c : A) :
    ‖remainder color w u mark κ c‖ ≤ 3 * (∑ l, |w l| * D)^2 * κ^2 := by
  have h : |axis color w u mark c| ≤ ∑ l, |w l| * D := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (hm _ _)).trans
      (mul_le_mul_of_nonneg_left (hu l) (abs_nonneg _))
  refine (quadratic (κ * axis color w u mark c)).trans ?_
  rw [abs_mul,mul_pow,sq_abs,mul_comm (κ^2),← mul_assoc]
  gcongr

theorem factor (c : A) :
    1 + (κ:ℂ) * (∑ j, slope color w u j * mark j c) + remainder color w u mark κ c =
      Complex.exp (Complex.I * Complex.ofReal (κ * axis color w u mark c)) := by
  have he : ∑ j, slope color w u j * mark j c =
      Complex.I * Complex.ofReal (axis color w u mark c) := by
    simp only [slope,axis,sum_mul,ite_mul,zero_mul,Complex.ofReal_sum,Complex.ofReal_mul,
      mul_sum,mul_assoc]
    rw [sum_comm]
    simp
  rw [he,remainder,Complex.ofReal_mul]
  ring

theorem product [Fintype J] (v : I → J → ℝ) (y : J → A) :
    Complex.exp (Complex.I * Complex.ofReal
      (∑ l, w l * ∑ i, κ * v l i * mark (color l) (y i))) =
      ∏ i, (1 + (κ:ℂ) * (∑ j, slope color w (fun l => v l i) j * mark j (y i)) +
        remainder color w (fun l => v l i) mark κ (y i)) := by
  simp_rw [factor]
  rw [← Complex.exp_sum,← mul_sum,← Complex.ofReal_sum]
  apply congrArg fun t : ℝ => Complex.exp (Complex.I * Complex.ofReal t)
  simp only [axis,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Phase
end
