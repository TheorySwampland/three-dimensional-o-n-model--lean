module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Operator
import Mathlib.Tactic

/-! Functional calculus bounds in the Euclidean operator norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open PhaseDiagram.Decay.Deficit Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {D Q U : Matrix I I ℝ} {P k m : ℕ}

theorem func_pow (hD : D.IsHermitian) (f : ℝ → ℝ) (k : ℕ) :
    (Schatten.func hD f) ^ k = Schatten.func hD (fun x => f x ^ k) := by
  induction k with
  | zero => simp only [pow_zero, Schatten.func_one]
  | succ k ih => simp only [pow_succ, ih, Schatten.func_mul]

theorem pow_eq (hD : D.IsHermitian) (k : ℕ) :
    D ^ k = Schatten.func hD (fun x => x ^ k) := by
  rw [← func_pow hD (fun x => x), Schatten.func_id]

theorem sub_eq (hD : D.IsHermitian) :
    1 - D = Schatten.func hD (fun x => 1 - x) := by
  have h := Schatten.func_add hD (f := fun _ => 1) (g := fun x => (-1 : ℝ) * x)
  rw [← Schatten.func_smul hD (f := fun x => x), Schatten.func_id, Schatten.func_one] at h
  simpa only [neg_one_smul, neg_one_mul, sub_eq_add_neg] using h

theorem norm_func_le (hD : D.IsHermitian) (f : ℝ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i, |f (hD.eigenvalues i)| ≤ c) :
    ‖Schatten.func hD f‖ ≤ c := by
  refine norm_le_of_dot hc fun x => ?_
  rw [← Schatten.dot_transpose_mul, Schatten.func_transpose, Schatten.func_mul,
    Schatten.dot_func]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Schatten.bessel_eigenvector hD x) (sq_nonneg c))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf i) 2

theorem trace_pow (hD : D.IsHermitian) (k : ℕ) :
    (D ^ k).trace = ∑ i, hD.eigenvalues i ^ k := by
  rw [pow_eq hD, Schatten.func, trace_sum]
  exact sum_congr rfl fun i _ => by
    rw [trace_smul, trace_vecMulVec, Schatten.eigenvector_dot, ite_eq_left rfl, smul_eq_mul, mul_one]

theorem norm_pow_trace (hD : D.PosSemidef) (hm : 0 < m) :
    Schatten.norm m D ^ m = (D ^ m).trace := by
  have h : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  rw [← Real.rpow_natCast, Schatten.norm_rpow_posSemidef h hD, trace_pow hD.isHermitian]
  simp only [Real.rpow_natCast]

theorem norm_pow_le_trace (hD : D.PosSemidef) (hm : 0 < m) :
    ‖D‖ ^ m ≤ (D ^ m).trace := by
  rw [← norm_pow_trace hD hm]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [← top_eq]
  exact Schatten.top_le_norm (by exact_mod_cast hm) _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
