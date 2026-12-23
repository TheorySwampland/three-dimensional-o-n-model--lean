module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Persistence
import Mathlib.Tactic.Ring

/-! The explicit decay of the persistence masses. The constant depends only on the mass which reaches the spread, not on the number of steps needed for it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set
open scoped ENNReal

variable {n m N : ℕ} {h c : ℝ}

theorem root_sum (N : ℕ) : (∑ k ∈ Finset.range N, 1 / √((k:ℝ)+1)) ≤ 2 * √(N:ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have ha : (0:ℝ) ≤ N := N.cast_nonneg
    have hp : 0 < √((N:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ (N:ℝ)+1 by positivity)
    have ht := Real.sq_sqrt ha
    have hh : 1 / √((N:ℝ)+1) ≤ 2 * √((N:ℝ)+1) - 2 * √(N:ℝ) := by
      rw [div_le_iff₀ hp]
      nlinarith only [hs,ht,sq_nonneg (√((N:ℝ)+1) - √(N:ℝ))]
    push_cast
    linarith only [ih,hh]

variable (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]

theorem below_le (hμ : μ.map (fun t => -t) = μ) (hm : μ univ ≤ 1) (n : ℕ) :
    path μ n (below n 0) ≤ ENNReal.ofReal (1 / √((n:ℝ)+1)) := by
  have ht : path μ n (below n 0) ≠ ∞ :=
    ((measure_mono (subset_univ _)).trans (path_univ_le μ hm n)).trans_lt ENNReal.one_lt_top |>.ne
  have hs := ENNReal.toReal_mono ENNReal.one_ne_top (below_square μ hμ hm n)
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,ENNReal.toReal_one] at hs
  rw [← ENNReal.ofReal_toReal ht]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hn),← Real.sqrt_sq ENNReal.toReal_nonneg,
    ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩
  rw [one_pow,mul_comm]
  exact_mod_cast hs

theorem persistence (hμ : μ.map (fun t => -t) = μ) (hm : μ univ ≤ 1) (hc : 0 < c)
    (hs : ENNReal.ofReal c ≤ path μ m {x | h ≤ pos x m}) (n : ℕ) :
    path μ n (below n h) ≤ ENNReal.ofReal (2/c * √(((m:ℝ)+1)/((n:ℝ)+1))) := by
  have hh := (mul_le_mul_left hs (path μ n (below n h))).trans (spread_mul_le μ hμ hm n m h)
  have hu : (∑ k ∈ Finset.range (m+1), path μ k (below k 0)) ≤
      ENNReal.ofReal (2 * √((m:ℝ)+1)) := by
    refine (Finset.sum_le_sum fun k _ => below_le μ hμ hm k).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ((root_sum (m+1)).trans_eq ?_)
    push_cast
    rfl
  have ht := hh.trans (mul_le_mul' (below_le μ hμ hm n) hu)
  have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [mul_comm,← ENNReal.le_div_iff_mul_le (.inl hc') (.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_div_of_pos hc] at ht
  refine ht.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [Real.sqrt_div (by positivity)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
