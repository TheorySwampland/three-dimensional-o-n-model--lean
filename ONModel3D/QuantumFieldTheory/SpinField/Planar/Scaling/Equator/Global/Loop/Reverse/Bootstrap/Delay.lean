module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Contraction with a fixed delay before the weighted supremum

A shift by a fixed number of dyadic levels can be included in the
denominator of a linear growth bound. This keeps the weighted tail
below twice the same denominator, independent of the delay. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open Set Real

variable {f : ℝ → ℝ} {K D r : ℝ} {N : ℕ}

theorem delay_weight (N j n : ℕ) :
    (4/5:ℝ)^n * (4+N+((j+N+n:ℕ):ℝ)) ≤ 2*(4+N+(j:ℝ)) := by
  simp only [Nat.cast_add]
  induction n with
  | zero =>
    rw [pow_zero,one_mul,Nat.cast_zero]
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  | succ n ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg
      (by norm_num : (0:ℝ) ≤ 4/5) n)) ih
    linarith only [Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) N,
      Nat.cast_nonneg (α := ℝ) n]

theorem shift_log (hr : 0 < r) (j : ℕ) :
    log (2+r*2^j) ≤ log (2+r) + j := by
  have h₁ : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have h₂ := log_le_log (by positivity : 0 < 2+r*2^j)
    (by linarith only [h₁] : 2+r*2^j ≤ (2+r)*2^j)
  rw [log_mul (by positivity) (by positivity),log_pow] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num :
    (0:ℝ)<2)) (Nat.cast_nonneg (α := ℝ) j)]

theorem delayed (hK : 0 ≤ K) (hg : ∀ r > (0:ℝ), f r ≤ K*(1+log (2+r)))
    (hD : 0 ≤ D) (h : ∀ r > (0:ℝ), f r ≤ D + (1/4) *
      sSup (range fun n : ℕ => (4/5:ℝ)^n * f (r*2^N*2^n))) (hr : 0 < r) :
    f r ≤ 2*D := by
  let M : ℝ := 4+N
  have hM : 0 < M := by unfold M; positivity
  let X := range fun j : ℕ => f (r*2^j) / (M+j)
  have hX : BddAbove X := by
    refine ⟨K*(1+log (2+r)),?_⟩
    rintro _ ⟨j,rfl⟩
    rw [div_le_iff₀ (by positivity),mul_assoc]
    refine (hg _ (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    have hx : 0 ≤ log (2+r) := log_nonneg (by linarith only [hr])
    have hy : 1 ≤ M := by unfold M; linarith only [Nat.cast_nonneg (α := ℝ) N]
    linarith only [shift_log hr j,hy,mul_le_mul_of_nonneg_left hy hx,
      mul_nonneg hx (Nat.cast_nonneg (α := ℝ) j)]
  let m := max 0 (sSup X)
  have hm : 0 ≤ m := le_max_left ..
  have trial (j : ℕ) : f (r*2^j) ≤ m * (M+j) :=
    (div_le_iff₀ (by positivity : 0 < M+j)).mp
      ((le_csSup hX (show f (r*2^j)/(M+j) ∈ X from ⟨j,rfl⟩)).trans (le_max_right ..))
  have bound (j : ℕ) : f (r*2^j) ≤ D+(1/4)*(m*(2*(M+j))) := by
    refine (h _ (by positivity)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (csSup_le (range_nonempty _) ?_) (by norm_num)))
    rintro _ ⟨n,rfl⟩
    have hh := trial (j+N+n)
    rw [pow_add,pow_add,← mul_assoc,← mul_assoc] at hh
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (4/5:ℝ)^n)).trans
      ((mul_left_comm ..).le.trans (mul_le_mul_of_nonneg_left (delay_weight N j n) hm))
  have ht : m ≤ D/M + m/2 := by
    refine max_le (by positivity) (csSup_le (range_nonempty _) ?_)
    rintro _ ⟨j,rfl⟩
    rw [div_le_iff₀ (by positivity)]
    linarith only [bound j,div_mul_cancel₀ D hM.ne',
      mul_nonneg (div_nonneg hD hM.le) (Nat.cast_nonneg (α := ℝ) j)]
  have hh := trial 0
  rw [pow_zero,mul_one,Nat.cast_zero,add_zero] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right ht hM.le,div_mul_cancel₀ D hM.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
