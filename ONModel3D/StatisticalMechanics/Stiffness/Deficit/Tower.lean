module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Block
public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Cesaro
import Mathlib.Tactic.FieldSimp

/-! The mean square of the current of a block against the sum of all current
correlations. Doubling a lateral side costs nothing, and doubling the time
costs a constant times the square of the section since the correlations
have cubic decay in time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory PhaseDiagram
open Twist (corr IsMirrored)

variable {N : ℕ+} {β C : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {a : Fin 3 → ℕ} {b : Fin 3}


theorem sum_inv_sq_le (m : ℕ) : ∑ s ∈ Finset.range m, 1 / ((s:ℝ) + 1)^2 ≤ 2 := by
  have h (m : ℕ) : ∑ s ∈ Finset.range (m+1), 1 / ((s:ℝ) + 1)^2 ≤ 2 - 1 / ((m:ℝ) + 1) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 : 1 / (((m+1 : ℕ):ℝ) + 1)^2 ≤ 1 / ((m:ℝ) + 1) - 1 / (((m+1 : ℕ):ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith only [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      linarith only [ih, h1]
  cases m with
  | zero => norm_num
  | succ m => exact (h m).trans (sub_le_self _ (by positivity))

theorem sum_inv_cube_le {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    ∑ t ∈ Finset.range m, 1 / (1 + (x + t))^3 ≤ 1 / x^2 := by
  have h : ∑ t ∈ Finset.range m, 1 / (1 + (x + t))^3 ≤ 1 / x^2 - 1 / (x + m)^2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 : 1 / (1 + (x + m))^3 ≤ 1 / (x + m)^2 - 1 / (x + (m+1 : ℕ))^2 := by
        have h2 : 0 < x + m := by positivity
        have h3 : x + ((m+1 : ℕ):ℝ) = 1 + (x + m) := by
          push_cast
          ring
        rw [h3, div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        have h4 : 0 ≤ (1 + (x + m))^2 * (((x + m)^2 + 3 * (x + m) + 1)) := by positivity
        linarith only [h4]
      linarith only [ih, h1]
  exact h.trans (sub_le_self _ (by positivity))

/-- Adjacent blocks in time have a bounded correlation. -/
theorem abs_crossMean_time_le (hC : ∀ z, |corr β ν (fun _ => T) timeLabel timeLabel z| *
    (1 + |(z 0 : ℝ)|)^3 ≤ C) (a : Fin 3 → ℕ) :
    |crossMean β ν T a 0| ≤ 2 * C * ((a 1 : ℝ) * a 2)^2 := by
  have hC0 : 0 ≤ C := (mul_nonneg (abs_nonneg _) (by positivity)).trans (hC 0)
  have h1 (x y : Site) (hx : x ∈ brick a) (hy : y ∈ brick a) :
      |corr β ν (fun _ => T) timeLabel timeLabel (y + side a 0 - x)| ≤
        C * (1 / (1 + (((a 0 : ℤ) - x 0 : ℤ) + (y 0 : ℤ) : ℝ))^3) := by
    have h2 := mem_brick.mp hx 0
    have h3 := mem_brick.mp hy 0
    have h4 : (y + side a 0 - x) 0 = (a 0 - x 0) + y 0 := by
      simp only [side, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same]
      ring
    have h5 : (0:ℤ) ≤ (a 0 - x 0) + y 0 := by omega
    have h6 := hC (y + side a 0 - x)
    have h7 : (0:ℝ) ≤ (((a 0 : ℤ) - x 0 : ℤ) : ℝ) + (y 0 : ℤ) := by exact_mod_cast h5
    rw [h4, Int.cast_add, abs_of_nonneg h7] at h6
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    exact h6
  have h2 (s : ℕ) (hs : s < a 0) : ∑ y ∈ brick a,
      C * (1 / (1 + (((a 0 : ℤ) - (s:ℤ) : ℤ) + (y 0 : ℤ) : ℝ))^3) ≤
        C * ((a 1 : ℝ) * a 2) * (1 / (((a 0 - 1 - s : ℕ) : ℝ) + 1)^2) := by
    rw [← Finset.mul_sum, sum_brick_time a fun t => 1 / (1 + (((a 0 : ℤ) - (s:ℤ) : ℤ) + (t:ℝ)))^3,
      mul_assoc C]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hC0
    have h3 : (((a 0 : ℤ) - (s:ℤ) : ℤ) : ℝ) = ((a 0 - 1 - s : ℕ) : ℝ) + 1 := by
      have h4 : (a 0 : ℤ) - s = ((a 0 - 1 - s : ℕ) : ℤ) + 1 := by omega
      exact_mod_cast h4
    simp only [Int.cast_natCast]
    rw [h3]
    exact sum_inv_cube_le (by linarith only [(Nat.cast_nonneg (a 0 - 1 - s) : (0:ℝ) ≤ _)]) _
  let G (s : ℤ) : ℝ := ∑ y ∈ brick a, C * (1 / (1 + (((a 0 : ℤ) - s : ℤ) + (y 0 : ℤ) : ℝ))^3)
  have h3 : |crossMean β ν T a 0| ≤ ∑ x ∈ brick a, G (x 0) := by
    rw [crossMean]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => h1 x y hx hy)
  rw [sum_brick_time a G] at h3
  have h4 : ∑ s ∈ Finset.range (a 0), G s ≤ C * ((a 1 : ℝ) * a 2) * 2 := by
    refine (Finset.sum_le_sum fun s hs => h2 s (Finset.mem_range.mp hs)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_reflect (fun s => 1 / ((s:ℝ) + 1)^2)]
    exact mul_le_mul_of_nonneg_left (sum_inv_sq_le _) (by positivity)
  refine h3.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring))

/-- Repeated doubling of the time. -/
theorem blockMean_time (hr : IsMirrored ν) (hC : ∀ z, |corr β ν (fun _ => T) timeLabel timeLabel z| *
    (1 + |(z 0 : ℝ)|)^3 ≤ C) (a : Fin 3 → ℕ) (r : ℕ) :
    2^r * (blockMean β ν T a - 4 * C * ((a 1 : ℝ) * a 2)^2) + 4 * C * ((a 1 : ℝ) * a 2)^2 ≤
      blockMean β ν T (Function.update a 0 (2^r * a 0)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let a' := Function.update a 0 (2^r * a 0)
    have h1 : Function.update a 0 (2^(r+1) * a 0) = double a' 0 := by
      simp only [double, a', Function.update_self, Function.update_idem]
      congr 1
      ring
    have h2 := (abs_le.mp (abs_crossMean_time_le hC a')).1
    have h3 : a' 1 = a 1 ∧ a' 2 = a 2 := ⟨rfl, rfl⟩
    rw [h3.1, h3.2] at h2
    rw [h1, blockMean_double hr.stationary, pow_succ]
    linarith only [ih, h2]

/-- Repeated doubling of a lateral side. -/
theorem blockMean_lateral (hr : IsMirrored ν) (hb : b ≠ 0) (a : Fin 3 → ℕ) (r : ℕ) :
    2^r * blockMean β ν T a ≤ blockMean β ν T (Function.update a b (2^r * a b)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : Function.update a b (2^(r+1) * a b) =
        double (Function.update a b (2^r * a b)) b := by
      simp only [double, Function.update_self, Function.update_idem]
      congr 1
      ring
    have h2 := two_mul_blockMean_le (β := β) (T := T) hr hb (Function.update a b (2^r * a b))
    rw [h1, pow_succ]
    linarith only [ih, h2]

/-- The current of a block with a long time axis. -/
theorem blockMean_le (hr : IsMirrored ν) (hs : Summable (corr β ν (fun _ => T) timeLabel timeLabel))
    (hC : ∀ z, |corr β ν (fun _ => T) timeLabel timeLabel z| * (1 + |(z 0 : ℝ)|)^3 ≤ C)
    (ha : ∀ k, 0 < a k) : blockMean β ν T a ≤
      (a 0 * (a 1 * a 2) : ℝ) * ∑' z, corr β ν (fun _ => T) timeLabel timeLabel z +
        4 * C * ((a 1 : ℝ) * a 2)^2 := by
  let S := ∑' z, corr β ν (fun _ => T) timeLabel timeLabel z
  let E := 4 * C * ((a 1 : ℝ) * a 2)^2
  let V : ℝ := a 0 * (a 1 * a 2)
  have hC0 : 0 ≤ C := (mul_nonneg (abs_nonneg _) (by positivity)).trans (hC 0)
  have hE : 0 ≤ E := by positivity
  have hV : 0 < V := by
    have h0 (k) : (0:ℝ) < a k := Nat.cast_pos.mpr (ha k)
    exact mul_pos (h0 0) (mul_pos (h0 1) (h0 2))
  change _ ≤ V * S + E
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨H, hH⟩ := exists_brick_sum_le hs (div_pos hε hV)
  let a₁ := Function.update a 0 (2^H * a 0)
  let a₂ := Function.update a₁ 1 (2^H * a₁ 1)
  let a₃ := Function.update a₂ 2 (2^H * a₂ 2)
  have h1 := blockMean_time (T := T) hr hC a H
  have h2 := blockMean_lateral (β := β) (T := T) hr (b := 1) (by decide) a₁ H
  have h3 := blockMean_lateral (β := β) (T := T) hr (b := 2) (by decide) a₂ H
  have ha₃ (k : Fin 3) : a₃ k = 2^H * a k := by
    fin_cases k <;> rfl
  have h4 := hH a₃ fun k => by
    rw [ha₃]
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (ha k))
  rw [← blockMean_eq hr.stationary] at h4
  have h5 : ∏ k, (a₃ k : ℝ) = 2^H * (2^H * (2^H * V)) := by
    simp only [ha₃, Fin.prod_univ_three, V]
    push_cast
    ring
  rw [h5] at h4
  change 2^H * (blockMean β ν T a - E) + E ≤ blockMean β ν T a₁ at h1
  have hp : (0:ℝ) < 2^H := by positivity
  have h6 : 2^H * (2^H * (2^H * (blockMean β ν T a - E))) ≤
      2^H * (2^H * (2^H * (V * (S + ε / V)))) := by
    refine le_trans ?_ (h3.trans (h4.trans_eq (by ring)))
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h2) hp.le
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hE).trans h1) hp.le
  have h7 := le_of_mul_le_mul_left (le_of_mul_le_mul_left (le_of_mul_le_mul_left h6 hp) hp) hp
  rw [mul_add, mul_div_cancel₀ _ hV.ne'] at h7
  linarith only [h7]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
