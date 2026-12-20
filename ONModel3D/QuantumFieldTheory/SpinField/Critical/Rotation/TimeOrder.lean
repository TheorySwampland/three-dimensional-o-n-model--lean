module

public import NonzeroQFT.InsertionTailOrder
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A cutoff threshold uniform in the length of the initial real word.
The numerical constant is deliberately loose. The chosen moment order is
one more than the integer part of exp(q/16). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open Real

theorem log_length_ge (k : ℕ) : 1 ≤ log (exp 1 + k) := by
  apply (le_log_iff_exp_le (by positivity)).mpr
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem time_order (k : ℕ) {q : ℝ} (hq : 16384 * log (exp 1 + k) ≤ q) :
    ∃ n : ℕ, exp (q/16) ≤ 2 * (n:ℝ) ∧
      log (exp 1 + ((n+1:ℕ):ℝ) + k) ≤ q/8 ∧
      log (exp 1 + ((n+1:ℕ):ℝ) + k)^(k+1) ≤ (2:ℝ)^n := by
  let v := q/64
  let n := ⌊exp (q/16)⌋₊
  have hv : 256 ≤ v := by unfold v; linarith [log_length_ge k]
  have hvs : v ≤ q/16 := by unfold v at *; linarith
  have hq₀ : 0 < q := by linarith [log_length_ge k]
  have hkv : exp 1 + k ≤ exp v := by
    apply (log_le_iff_le_exp (by positivity)).mp
    unfold v
    linarith [log_length_ge k]
  have hv₀ : 256 ≤ exp v := by linarith [add_one_le_exp v]
  have hvq : exp v ≤ exp (q/16) := exp_le_exp.mpr hvs
  have hlo : exp (q/16) ≤ 2*(n:ℝ) := by
    have ht : exp (q/16) < (n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hhi : (n:ℝ) ≤ exp (q/16) := Nat.floor_le (exp_nonneg _)
  let L := log (exp 1 + ((n+1:ℕ):ℝ) + k)
  have hL : L ≤ q/8 := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    push_cast
    calc
      _ ≤ 3 * exp (q/16) := by linarith
      _ ≤ exp (q/16)*exp (q/16) := mul_le_mul_of_nonneg_right (by linarith) (exp_nonneg _)
      _ = exp (q/8) := by rw [← exp_add]; congr 1; ring
  refine ⟨n,hlo,hL,?_⟩
  have hLp : 0 < L := by
    apply log_pos
    linarith [add_one_le_exp 1,Nat.cast_nonneg (α := ℝ) (n+1),Nat.cast_nonneg (α := ℝ) k]
  have hqv : q ≤ exp (v+v)/4 := by
    rw [exp_add]
    have he : q/64 ≤ exp v := by
      change v ≤ exp v
      linarith [add_one_le_exp v]
    nlinarith [mul_le_mul he hv₀ (by norm_num : (0:ℝ) ≤ 256) (exp_nonneg v)]
  change L^(k+1) ≤ (2:ℝ)^n
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  calc
    _ ≤ exp v * (exp (v+v)/4) := by
      apply mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hLp).trans
        (show L - 1 ≤ exp (v+v)/4 by linarith)) (Nat.cast_nonneg _) |>.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast
      linarith [add_one_le_exp 1]
    _ = exp (v+(v+v))/4 := by rw [exp_add v (v+v)]; ring
    _ ≤ exp (q/16)/4 := by
      apply div_le_div_of_nonneg_right (exp_le_exp.mpr _) (by norm_num)
      unfold v
      linarith
    _ ≤ (n:ℝ)*log 2 := by
      have hh : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
      linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
