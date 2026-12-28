module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Opening.Raw

/-! The external labels contribute nonnegative powers of the remaining
radii. Their derivative cancels the charge imbalance at the active site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Opening

open StatisticalMechanics PhaseDiagram
open NonGaussian.Bridge Sector
open XY (evaluation coefficient)
open XY.Current (ratePower monomial)

variable {V E : Type} [Fintype V] [Fintype E] (g : NonGaussian.Bridge.Graph V E)

def power (A B : V → ℤ) (q : V → ℝ) : ℝ :=
  ratePower (Real.sqrt ∘ q) (fun x => (A x - B x).toNat)

theorem continuous_power (A B : V → ℤ) : Continuous (power A B) :=
  continuous_finsetProd _ fun x _ => (continuous_apply x).sqrt.pow _

theorem power_shift (A B C : V → ℤ) (q : V → ℝ) :
    power (A+C) (B+C) q = power A B q := by
  simp only [power,Pi.add_apply,add_sub_add_right_eq_sub]

variable [DecidableEq V]

def weighted (o i : V) (A B : V → ℤ) (x : V) (q : V → ℝ) : ℝ :=
  power A B q * raw g o i A B x q

theorem continuous_weighted (o i : V) (A B : V → ℤ) (x : V) :
    Continuous (weighted g o i A B x) := (continuous_power A B).mul (continuous_raw _ _ _ _ _ _)

theorem weighted_deriv (o i : V) (A B : V → ℤ) (x : V) (ho : x ≠ o) (h : B x ≤ A x)
    {q : V → ℝ} (hq : ∀ y, 0 < q y) :
    HasDerivAt (fun t => weighted g o i A B x (Function.update q x t))
      ((if x = i then power A B q * (value g A q * value g B q) else 0) +
        ∑ y, g.jump x y * (weighted g o i A B y q +
          weighted g o i (A + unit x - unit y) (B + unit x - unit y) y q)) (q x) := by
  have hc : (↑(A x - B x).toNat : ℝ) = (A x : ℝ) - B x := by
    rw [← Int.cast_sub,← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h)]
  have hd : HasDerivAt (fun t => power A B (Function.update q x t))
      (((A x : ℝ) - B x) * power A B q / (2*q x)) (q x) := by
    rw [← hc]
    exact amplitude_deriv (fun y => (A y - B y).toNat) q x (hq x)
  refine (hd.fun_mul (raw_deriv g o i A B x ho hq)).congr_deriv ?_
  rw [Function.update_eq_self]
  have he (y : V) : power (A + unit x - unit y) (B + unit x - unit y) q = power A B q := by
    rw [add_sub_assoc,add_sub_assoc B,power_shift]
  have hs : (∑ y, g.jump x y * (weighted g o i A B y q +
      weighted g o i (A + unit x - unit y) (B + unit x - unit y) y q)) =
      power A B q * ∑ y, g.jump x y * (raw g o i A B y q +
        raw g o i (A + unit x - unit y) (B + unit x - unit y) y q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [weighted,weighted,he]
    ring
  rw [hs]
  split <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Opening
end
