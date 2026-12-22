module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole.Result

/-! Translate the even Taylor coefficients and the first odd insertions back to normalized XY chain masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection

open MeasureTheory Sector Prediction
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (mean prior Admits projection)
open scoped InnerProductSpace ComplexConjugate
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r w : I → ℝ} {a : I}

def moments (w q : I → ℝ) (n : ℕ) :=
  mean (LY.energy g q) (fun σ => projection (profile w q) 0 σ ^ n)

omit [DecidableEq I] in
theorem split (hw : 0 ≤ w) (q : I → ℝ) :
    LeeYang.HasSplitApproximation (moments g w q) :=
  LeeYang.approximation_of_admits (LY.admits g q) (profile_nonneg hw _)

theorem coeff_eq (w q : I → ℝ) (k : ℕ) :
    LeeYang.momentCoeff (moments g w q) (2*k) =
      family g w k q / ((4:ℝ)^k * k.factorial) := by
  have hc : ((2*k).choose k:ℝ) * k.factorial * k.factorial = (↑(2*k).factorial:ℝ) := by
    exact_mod_cast (by simpa only [two_mul,Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k k) :
      (2*k).choose k * k.factorial * k.factorial = (2*k).factorial)
  have he : (2:ℝ)^(2*k) * moments g w q (2*k) = ((2*k).choose k:ℝ) * raw g w k q :=
    even g w q k
  rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num] at he
  rw [LeeYang.momentCoeff,family,div_div,div_eq_div_iff (by positivity) (by positivity)]
  rw [← hc]
  linear_combination (k.factorial:ℝ)^2 * he

theorem second (w q : I → ℝ) : moments g w q 2 = variance g w q / 2 := by
  have h := coeff_eq g w q 1
  norm_num [LeeYang.momentCoeff,Nat.factorial,family_one] at h
  linarith only [h]

theorem fourth (w q : I → ℝ) : moments g w q 4 = 3/4 * family g w 2 q := by
  have h := coeff_eq g w q 2
  norm_num [LeeYang.momentCoeff,Nat.factorial] at h
  linarith only [h]

def inserted (w q : I → ℝ) (a : I) (n : ℕ) :=
  mean (LY.energy g q) (fun σ => projection (profile w q) 0 σ ^ n *
    projection (profile (Pi.single a 1) q) 0 σ)

theorem first (w q : I → ℝ) (a : I) :
    inserted g w q a 1 = spread g w q a / 2 := by
  have he : (2:ℝ)^1 * inserted g w q a 1 = ((1:ℕ).choose 0:ℝ) * carry g w 0 a q :=
    odd g w q 0 a
  norm_num [carry_zero] at he
  linarith only [he]

theorem third (w q : I → ℝ) (a : I) :
    inserted g w q a 3 = 3/8 * carry g w 1 a q := by
  have he : (2:ℝ)^3 * inserted g w q a 3 = ((3:ℕ).choose 1:ℝ) * carry g w 1 a q :=
    odd g w q 1 a
  norm_num at he
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection
end
