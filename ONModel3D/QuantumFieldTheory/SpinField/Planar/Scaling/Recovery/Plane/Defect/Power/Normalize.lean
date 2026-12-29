module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Power
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring

/-! The lower pressure bound supplies the normalization factor in the defect estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem normalize_power {x y z p : ℝ} {t l : ℕ} (hz : 0 ≤ z) (hl : 1 ≤ l)
    (hpow : x^(4*l^2) ≤ y^(8*t*(l^2-1)) * z^(l^2))
    (hpressure : Real.exp (p * (l : ℝ)^2) ≤ y) :
    (x / y^(2*t))^4 ≤ z / Real.exp (8*(t : ℝ)*p) := by
  let n := l^2
  let e := 8*t*(n-1)
  let E := Real.exp (8*(t : ℝ)*p)
  have hn : 0 < n := pow_pos (show 0 < l by omega) 2
  have hy : 0 < y := (Real.exp_pos _).trans_le hpressure
  have hE : 0 < E := Real.exp_pos _
  have hden : 2*t*(4*n) = e + 8*t := by
    calc
      _ = 8*t*n := by ring
      _ = 8*t*((n-1)+1) := by rw [Nat.sub_add_cancel hn]
      _ = _ := by dsimp only [e]; ring
  have hdiv : x^(4*n) / y^e ≤ z^n :=
    (div_le_iff₀ (pow_pos hy e)).mpr (hpow.trans_eq (mul_comm _ _))
  have hExp : E^n ≤ y^(8*t) := by
    calc
      _ = (Real.exp (p * (l : ℝ)^2))^(8*t) := by
        dsimp only [E,n]
        rw [← Real.exp_mul_natCast,← Real.exp_mul_natCast]
        congr 1
        push_cast
        ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hpressure (8*t)
  apply le_of_pow_le_pow_left₀ hn.ne' (div_nonneg hz hE.le)
  calc
    _ = (x^(4*n) / y^e) / y^(8*t) := by
      rw [← pow_mul,div_pow,← pow_mul,hden,pow_add,div_div]
    _ ≤ z^n / y^(8*t) := div_le_div_of_nonneg_right hdiv (pow_nonneg hy.le _)
    _ ≤ z^n / E^n := div_le_div_of_nonneg_left (pow_nonneg hz n) (pow_pos hE n) hExp
    _ = _ := (div_pow _ _ _).symm

theorem normalized_bound {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] (K : Matrix I I ℝ) (B : Matrix J J ℝ) (C : Matrix L L ℝ)
    (hK : K.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) (t l : ℕ) (hl : 1 ≤ l)
    (htrace : ∀ a : ℕ, 0 < a →
      (B^a).trace^(4*l^2) ≤ (K^(a*t)).trace^(8*(l^2-1)) * (C^a).trace^(l^2))
    {p : ℝ} (hpressure : Real.exp (p * (l : ℝ)^2) ≤ ‖K‖) :
    (‖B‖ / ‖K‖^(2*t))^4 ≤ C.trace / Real.exp (8*(t : ℝ)*p) :=
  normalize_power hC.trace_nonneg hl (power_bound K B C hK hB hC t l htrace) hpressure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect
end
