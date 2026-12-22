module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Path

/-! Second moments used to estimate the finite-step remainder.
The error has a separate weight, tending to infinity as the time
mesh shrinks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

open scoped ComplexConjugate
variable {I : Type} [Fintype I]

def size (d : I → ℂ) := ∑ i, ‖d i‖

def square (z : Vec I) := ∑ S, ‖z S‖^2

theorem size_nonneg (d : I → ℂ) : 0 ≤ size d := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem square_nonneg (z : Vec I) : 0 ≤ square z := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem single_square (z : Vec I) (S : Finset I) : ‖z S‖^2 ≤ square z :=
  Finset.single_le_sum (f := fun T => ‖z T‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ S)

theorem norm_le (z : Vec I) (S : Finset I) : ‖z S‖ ≤ Real.sqrt (square z) :=
  Real.le_sqrt_of_sq_le (single_square z S)

variable [DecidableEq I]

theorem norm_diff (z : Vec I) (d : I → ℂ) (S : Finset I) :
    ‖diff d z S‖ ≤ size d * Real.sqrt (square z) := by
  rw [diff_eq,size,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases hi : i ∈ S
  · rw [cut_in hi]; exact norm_le _ _
  rw [cut_out hi,norm_zero]; exact Real.sqrt_nonneg _

theorem diff_sq (z : Vec I) (d : I → ℂ) (S : Finset I) :
    ‖diff d z S‖^2 ≤ size d ^ 2 * square z := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_diff z d S) 2
  rwa [mul_pow,Real.sq_sqrt (square_nonneg _)] at h

theorem square_diff (z : Vec I) (d : I → ℂ) :
    square (diff d z) ≤ Fintype.card (Finset I) * size d ^ 2 * square z := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun S _ => diff_sq z d S
  rwa [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc] at hh

theorem square_cut (z : Vec I) (i : I) : square (cut i z) ≤ Fintype.card (Finset I) * square z := by
  have h : ∀ S, ‖cut i z S‖^2 ≤ square z := by
    intro S
    by_cases hi : i ∈ S
    · rw [cut_in hi]; exact single_square _ _
    rw [cut_out hi,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact square_nonneg _
  have hh := Finset.sum_le_sum (s := Finset.univ) fun S _ => h S
  rwa [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh

namespace Branch

def debt (p : Branch I) := ∑ i, square (p.error i)

def energy (p : Branch I) (r : ℝ) := square p.z + r^2 * p.debt

variable (p : Branch I)

theorem debt_nonneg : 0 ≤ p.debt := Finset.sum_nonneg fun _ _ => square_nonneg _

theorem energy_nonneg (r : ℝ) : 0 ≤ p.energy r :=
  add_nonneg (square_nonneg _) (mul_nonneg (sq_nonneg _) p.debt_nonneg)

theorem initial_energy (h : I → ℂ) (r : ℝ) : (start h).energy r = square (product h) := by
  simp only [energy,debt,error_start]
  simp [square,start]

theorem error_le (i : I) : square (p.error i) ≤ p.debt :=
  Finset.single_le_sum (f := fun j => square (p.error j)) (fun _ _ => square_nonneg _)
    (Finset.mem_univ i)

theorem mixed {r : ℝ} (hr : 0 < r) (i : I) :
    Real.sqrt (square p.z) * Real.sqrt (square (p.error i)) ≤ p.energy r / r := by
  rw [le_div_iff₀ hr,energy]
  have h₁ := square_nonneg p.z
  have h₂ := square_nonneg (p.error i)
  have h := sq_nonneg (Real.sqrt (square p.z) - r * Real.sqrt (square (p.error i)))
  nlinarith only [h, Real.sq_sqrt h₁,congrArg (fun t => r^2 * t) (Real.sq_sqrt h₂),
    mul_le_mul_of_nonneg_left (p.error_le i) (sq_nonneg r), h₁,
    mul_nonneg (sq_nonneg r) p.debt_nonneg]

end Branch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end
