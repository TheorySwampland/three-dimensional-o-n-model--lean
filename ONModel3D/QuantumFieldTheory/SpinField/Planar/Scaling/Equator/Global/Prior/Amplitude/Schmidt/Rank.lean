module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Entropy of a decreasing list from its rank tails

The reference weights decay with the square of the rank. The first weight
is separated, so that a large first weight gives a small entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt

open Real MeasureTheory Set

variable {n : ℕ} {l : Fin n → ℝ} {ε V U : ℝ}

theorem rank_le (hl : Antitone l) (h0 : ∀ i, 0 ≤ l i) (h1 : ∑ i, l i = 1) (i : Fin n) :
    l i ≤ 1 / ((i:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity)]
  have h : ∑ _j ∈ Finset.Iic i, l i ≤ ∑ j ∈ Finset.Iic i, l j :=
    Finset.sum_le_sum fun j hj => hl (Finset.mem_Iic.mp hj)
  rw [Finset.sum_const,Fin.card_Iic,nsmul_eq_mul] at h
  push_cast at h
  have h' : ∑ j ∈ Finset.Iic i, l j ≤ ∑ j, l j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => h0 j
  linarith only [h,h',h1]

theorem reference (n : ℕ) : ∑ i : Fin n, 1 / ((i:ℝ)+2)^2 ≤ 1 - 1 / ((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    have hp : 0 < (n:ℝ)+1 := by positivity
    have hq : 0 < (n:ℝ)+2 := by positivity
    have he : 1 / ((n:ℝ)+2)^2 ≤ 1 / ((n:ℝ)+1) - 1 / ((n:ℝ)+2) := by
      rw [div_sub_div _ _ hp.ne' hq.ne',div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hp,hq]
    have hc : ((n+1:ℕ):ℝ)+1 = (n:ℝ)+2 := by push_cast; ring
    rw [hc]
    linarith only [h,he]

theorem tangent {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) : negMulLog x ≤ r - x - x * log r := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using hr.le
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hr hx)) hx.le
  rw [log_div hr.ne' hx.ne',mul_sub,mul_sub,mul_one,mul_div_cancel₀ _ hx.ne'] at h
  rw [negMulLog]
  linarith only [h]

theorem gibbs (h0 : ∀ i, 0 ≤ l i) (h1 : ∑ i, l i = 1)
    (hε : ∀ i : Fin n, (i:ℕ) = 0 → 1 - l i ≤ ε) (hV : 0 ≤ V) :
    ∑ i, negMulLog (l i) ≤ V * ε + exp (-V) + 2 * ∑ i, l i * log ((i:ℝ)+1) := by
  cases n with
  | zero => simp at h1
  | succ n =>
    rw [Fin.sum_univ_succ] at h1 ⊢
    rw [Fin.sum_univ_succ (fun i => l i * _)]
    have hf := negMulLog_le_one_sub_self (h0 0)
    have hh := hε 0 rfl
    have hs (i : Fin n) : negMulLog (l i.succ) ≤
        exp (-V) * (1 / ((i:ℝ)+2)^2) - l i.succ + V * l i.succ +
          2 * (l i.succ * log (((i.succ:Fin (n+1)):ℝ)+1)) := by
      have hp : 0 < (i:ℝ)+2 := by positivity
      have h := tangent (h0 i.succ) (mul_pos (exp_pos (-V)) (one_div_pos.mpr (sq_pos_of_pos hp)))
      rw [log_mul (exp_pos _).ne' (one_div_pos.mpr (sq_pos_of_pos hp)).ne',log_exp,one_div,
        log_inv,log_pow] at h
      have hc : ((i.succ:Fin (n+1)):ℝ)+1 = (i:ℝ)+2 := by
        rw [Fin.val_succ]; push_cast; ring
      rw [hc,one_div]
      push_cast at h
      linarith only [h]
    have hq := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hs i
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hq
    have hr := mul_le_mul_of_nonneg_left ((reference n).trans (sub_le_self 1 (by positivity)))
      (exp_pos (-V)).le
    have hv := mul_le_mul_of_nonneg_left (show ∑ i : Fin n, l i.succ ≤ ε by linarith only [h1,hh]) hV
    simp only [Fin.val_zero,Nat.cast_zero,zero_add,log_one,mul_zero] at *
    linarith only [hf,hq,hr,hv,h1]

theorem step_integrable (c x : ℝ) :
    IntervalIntegrable (fun u : ℝ => if 4*u ≤ c then x else 0) volume V U := by
  have h : (fun u : ℝ => if 4*u ≤ c then x else 0) = fun u => x * (if 4*u ≤ c then 1 else 0) := by
    ext u; split_ifs <;> simp
  rw [h]
  refine IntervalIntegrable.const_mul (Antitone.intervalIntegrable fun a b hab => ?_) x
  split_ifs with ha hb
  · exact le_rfl
  · linarith only [ha,hb,hab]
  · exact zero_le_one
  exact le_rfl

theorem step_le {c x : ℝ} (hx : 0 ≤ x) (hVU : V ≤ U) (hc : c ≤ 4*U) :
    x * c ≤ 4 * (V * x) + 4 * ∫ u in V..U, if 4*u ≤ c then x else 0 := by
  have hn (a b : ℝ) (hab : a ≤ b) : 0 ≤ ∫ u in a..b, if 4*u ≤ c then x else 0 :=
    intervalIntegral.integral_nonneg hab fun u _ => by split_ifs <;> [exact hx; exact le_rfl]
  rcases le_total c (4*V) with h | h
  · have := mul_le_mul_of_nonneg_left h hx
    linarith only [this,hn V U hVU]
  have ha : V ≤ c/4 := by linarith only [h]
  have hb : c/4 ≤ U := by linarith only [hc]
  have he : (∫ u in V..c/4, if 4*u ≤ c then x else 0) = (c/4-V) * x := by
    rw [← smul_eq_mul,← intervalIntegral.integral_const]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ha] at hu
    have hh : 4*u ≤ c := by linarith only [hu.2]
    simp only [hh,ite_true]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c/4)
    (step_integrable c x) (step_integrable c x),he]
  linarith only [hn (c/4) U hb]

/-- The logarithmic rank moment is an integral of the tails. Below `V`
the tail is at most the loss of the first weight. -/
theorem layer {R : ℝ → ℝ} (h0 : ∀ i, 0 ≤ l i) (h1 : ∑ i, l i = 1)
    (hε : ∀ i : Fin n, (i:ℕ) = 0 → 1 - l i ≤ ε) (hV : 0 ≤ V) (hVU : V ≤ U)
    (hn : log n ≤ 4*U) (hR : IntervalIntegrable R volume V U)
    (ht : ∀ u ∈ Icc V U, ∑ i : Fin n, (if 4*u ≤ log ((i:ℝ)+1) then l i else 0) ≤ R u) :
    ∑ i, l i * log ((i:ℝ)+1) ≤ 4 * (V * ε + ∫ u in V..U, R u) := by
  have hi : (∫ u in V..U, ∑ i : Fin n, (if 4*u ≤ log ((i:ℝ)+1) then l i else 0)) ≤
      ∫ u in V..U, R u := by
    refine intervalIntegral.integral_mono_on hVU ?_ hR ht
    have h := IntervalIntegrable.sum (Finset.univ : Finset (Fin n)) fun i _ =>
      step_integrable (V := V) (U := U) (log (((i:Fin n):ℝ)+1)) (l i)
    exact h.congr fun u _ => Finset.sum_apply _ _ _
  rw [intervalIntegral.integral_finsetSum fun i _ => step_integrable _ _] at hi
  have hl (i : Fin n) : log ((i:ℝ)+1) ≤ 4*U := by
    refine (log_le_log (by positivity) ?_).trans hn
    exact_mod_cast i.isLt
  have hp (i : Fin n) : 0 ≤ ∫ u in V..U, (if 4*u ≤ log ((i:ℝ)+1) then l i else 0) :=
    intervalIntegral.integral_nonneg hVU fun u _ => by
      split_ifs <;> [exact h0 i; exact le_rfl]
  cases n with
  | zero => simp at h1
  | succ n =>
    have hh := hε 0 rfl
    have hs := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
      step_le (h0 i.succ) hVU (hl i.succ)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at hs
    rw [Fin.sum_univ_succ] at h1 hi ⊢
    have hv := mul_le_mul_of_nonneg_left (show ∑ i : Fin n, l i.succ ≤ ε by linarith only [h1,hh]) hV
    have hz : l 0 * log (((0:Fin (n+1)):ℝ)+1) = 0 := by simp
    rw [hz]
    linarith only [hs,hi,hv,hp 0]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt
end
