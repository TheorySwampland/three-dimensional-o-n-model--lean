module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A dyadic majorant with geometric discount. A logarithmic upper
bound suffices to make the supremum finite at every positive radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open Set Real

def future (f : ℝ → ℝ) (r : ℝ) :=
  sSup (range fun n : ℕ => (4/5:ℝ)^n * f (r * 2^n))

def FiniteWeight (f : ℝ → ℝ) : Prop :=
  ∀ r > (0:ℝ), BddAbove (range fun n : ℕ => (4/5:ℝ)^n * f (r * 2^n))

namespace FiniteWeight

variable {f : ℝ → ℝ} {C r : ℝ}

theorem of_log (hc : 0 ≤ C) (h : ∀ r > (0:ℝ), f r ≤ C * (1+log (2+r))) :
    FiniteWeight f := by
  intro r hr
  refine ⟨C * (1 + log (2+r) + 4 * log 2),?_⟩
  rintro _ ⟨n,rfl⟩
  have h₁ := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)
  have h₂ := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5/4) (n := n)
  have hn : (n:ℝ) ≤ 4 * (5/4:ℝ)^n := by
    have hh := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/4) n
    rw [show (1:ℝ)+1/4 = 5/4 by norm_num] at hh
    linarith only [hh]
  have hl : log (2+r*2^n) ≤ log (2+r) + n * log 2 := by
    have hv := log_le_log (by positivity : 0 < 2+r*2^n)
      (by linarith only [h₁] : 2+r*2^n ≤ (2+r)*2^n)
    rwa [log_mul (by positivity) (by positivity),log_pow] at hv
  have hq : 1+log (2+r*2^n) ≤ (5/4:ℝ)^n * (1+log (2+r) + 4 * log 2) := by
    have hlr := log_nonneg (by linarith only [hr] : 1 ≤ 2+r)
    have hlt := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    linarith only [hl,h₂,mul_le_mul_of_nonneg_right hn hlt,
      mul_le_mul_of_nonneg_right h₂ hlr]
  refine (mul_le_mul_of_nonneg_left ((h _ (by positivity)).trans
    (mul_le_mul_of_nonneg_left hq hc)) (by positivity : 0 ≤ (4/5:ℝ)^n)).trans_eq ?_
  rw [mul_left_comm,← mul_assoc ((4/5:ℝ)^n),← mul_pow,show (4/5:ℝ)*(5/4) = 1 by norm_num,one_pow,one_mul]

theorem entry (h : FiniteWeight f) (hr : 0 < r) (n : ℕ) :
    (4/5:ℝ)^n * f (r * 2^n) ≤ future f r :=
  le_csSup (h r hr) (mem_range_self n)

theorem le (h : FiniteWeight f) (hr : 0 < r) : f r ≤ future f r := by
  simpa only [pow_zero,mul_one,one_mul] using h.entry hr 0

theorem mono (h : FiniteWeight f) (hm : MonotoneOn f (Ioi 0)) :
    MonotoneOn (future f) (Ioi 0) := by
  intro r hr s hs hrs
  change 0 < r at hr
  change 0 < s at hs
  apply csSup_le (range_nonempty _)
  rintro _ ⟨n,rfl⟩
  refine le_trans ?_ (h.entry hs n)
  exact mul_le_mul_of_nonneg_left (hm (show 0 < r*2^n by positivity)
    (show 0 < s*2^n by positivity) (mul_le_mul_of_nonneg_right hrs (by positivity))) (by positivity)

theorem step (h : FiniteWeight f) (hr : 0 < r) : future f (2*r) ≤ 5/4 * future f r := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨n,rfl⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.entry hr (n+1)) (by norm_num : 0 ≤ (5/4:ℝ)))
  dsimp only
  rw [pow_succ,pow_succ,show 2*r*2^n = r*(2^n*2) by ring]
  exact le_of_eq (by ring)

end FiniteWeight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
