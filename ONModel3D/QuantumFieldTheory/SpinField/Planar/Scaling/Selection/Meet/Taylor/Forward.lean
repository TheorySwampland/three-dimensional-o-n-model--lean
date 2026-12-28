module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Logarithm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The forward log marginal has an arbitrary-order estimate under
the same symmetric log moment as the true backward predictor. A
small real denominator on an exceptional conditional atom is paid
for by the log moment on that atom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor

open UniqueCFT.Report Finset PowerSeries

variable {Ω : Type*} [Fintype Ω] (q : Law Ω) (L : Ω → ℝ)

theorem tangent_lower : q.mean L ≤ Real.log (normal q L 1) := by
  let z := normal q L 1
  have hp : 0 < z := normal_pos _ _ _
  have he : q.mean (fun x => L x - Real.log z + 1) ≤ q.mean (fun x => Real.exp (L x) * z⁻¹) := by
    refine q.mean_mono fun x => (Real.add_one_le_exp _).trans_eq ?_
    rw [Real.exp_sub,Real.exp_log hp,div_eq_mul_inv]
  rw [q.mean_add,q.mean_sub,q.mean_const,q.mean_const,q.mean_mul_const] at he
  have h : q.mean (fun x => Real.exp (L x)) = z := by simp only [z,normal,one_mul]
  rw [h,mul_inv_cancel₀ hp.ne'] at he
  change q.mean L ≤ Real.log z
  linarith only [he]

theorem tangent_upper :
    normal q L 1 * Real.log (normal q L 1) ≤ numerator q L L 1 := by
  let z := normal q L 1
  have hp : 0 < z := normal_pos _ _ _
  have he : q.mean (fun x => (Real.log z + 1) * Real.exp (L x) - L x * Real.exp (L x)) ≤
      q.mean (fun _ => z) := by
    refine q.mean_mono fun x => ?_
    have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (Real.log z - L x))
      (Real.exp_pos (L x)).le
    rw [Real.exp_sub,Real.exp_log hp,div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hu
    linarith only [hu]
  rw [q.mean_sub,q.mean_const_mul,q.mean_const] at he
  have h : q.mean (fun x => Real.exp (L x)) = z := by simp only [z,normal,one_mul]
  rw [h] at he
  change z * Real.log z ≤ numerator q L L 1
  simp only [numerator,one_mul]
  linarith only [he]

variable {q L} {δ : ℝ} {m n : ℕ}

theorem log_bound (hδ : 0 < δ) (hm : moment q L m ≤ δ^m) (hj : 1 ≤ m) :
    |Real.log (normal q L 1)| ≤ 4 * δ := by
  have ht := tilted (t := 1) ⟨zero_le_one,le_rfl⟩ hδ hm hj
  have hb := base hδ hm hj
  rw [pow_one] at ht
  simp only [pow_one] at hb
  apply abs_le.mpr
  constructor
  · have hx := (q.abs_mean_le L).trans hb
    linarith only [neg_le_abs (q.mean L),hx,tangent_lower q L,hδ]
  rcases le_total (normal q L 1) 1 with hu | hu
  · exact (Real.log_nonpos (normal_pos q L 1).le hu).trans (by positivity)
  have hn : numerator q L L 1 ≤ (3+normal q L 1) * δ := by
    refine (q.mean_mono ?_).trans ht
    intro x
    rw [pow_one,mul_comm (L x)]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le |>.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _))
  apply le_of_mul_le_mul_left _ (normal_pos q L 1)
  refine (tangent_upper q L).trans (hn.trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hu]) hδ.le

theorem log_large (hδ : 0 < δ) (hu : 1/4 ≤ δ)
    (hm : moment q L m ≤ δ^m) (hn : n+2 ≤ m) :
    |WordJet.read (n+1) (logarithm q L)| ≤ 3^(n+1) * (4^(n+2) * δ^(n+2)) := by
  rw [WordJet.read,sum_range_succ',log_zero,add_zero]
  have hx (x : Ω) : |L x| ≤ |L x|^1 := by rw [pow_one]
  have he (i : ℕ) (hi : i ∈ range (n+1)) :
      |coeff (i+1) (logarithm q L)| ≤ 2 * 3^i * (4^(n+2) * δ^(n+2)) := by
    rw [log_coeff,abs_div,abs_of_nonneg (by positivity : 0 ≤ (i+1:ℝ))]
    rw [mem_range] at hi
    exact (div_le_self (abs_nonneg _) (by simp)).trans
      ((response_bound hx hδ hm (by omega : i+1 ≤ m)).trans
        (mul_le_mul_of_nonneg_left (raise hu (by omega)) (by positivity)))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans ?_)
  rw [← sum_mul,← cost (n+1)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

def logCost (n : ℕ) := 7 * 3^(n+1) * (n+2:ℝ) + (4 + 3^(n+1)) * 4^(n+2)

theorem log_remainder (hδ : 0 < δ) (hm : moment q L m ≤ δ^m) (hn : n+2 ≤ m) :
    |Real.log (normal q L 1) - WordJet.read (n+1) (logarithm q L)| ≤
      logCost n * δ^(n+2) := by
  rw [logCost,add_mul]
  rcases le_total δ (1/4) with hu | hu
  · obtain ⟨t,ht,he⟩ := mean_value q L n
    rw [he]
    exact le_add_of_le_of_nonneg
      (small (d := 1) (fun x => by rw [pow_one]) ht hδ hu hm hn) (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ((abs_sub _ _).trans ?_)
  rw [mul_assoc (4 + _),add_mul]
  refine add_le_add ((log_bound hδ hm (by omega)).trans ?_) (log_large hδ hu hm hn)
  exact mul_le_mul_of_nonneg_left
    ((pow_one δ).symm.le.trans (raise hu (by omega))) (by positivity)

theorem log_power (q : Law Ω) (L : Ω → ℝ) (n : ℕ) {p : ℕ} (hp : 0 < p) :
    |Real.log (normal q L 1) - WordJet.read (n+1) (logarithm q L)|^p ≤
      logCost n ^ p * moment q L ((n+2)*p) :=
  at_moment q L (Nat.succ_pos (n+1)) hp fun _ hδ h =>
    log_remainder hδ h (Nat.le_mul_of_pos_right _ hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor
