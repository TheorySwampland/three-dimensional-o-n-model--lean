module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A polynomial number of local tests and a cubic shielding window
preserve arbitrary precision under the two complete path laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse

open Real Filter Finset

open scoped Classical Topology

namespace History

variable {H : History} {a α : ℝ} {R : ℕ}

/-- Use a fourth root α of the common scale for the intermediate good
set. The loss of one power in variation absorbs the number of records. -/
theorem precision (hα : 0 < α) (hα' : α ≤ 1/8) (ha : a = α ^ 4)
    (hn : H.length * α ≤ 1/16)
    (hs : Screen H (α ^ 3) (a ^ (R+1))) (h : Shield H (a ^ (2*R+3))) :
    H.Accurate (α ^ 3) (a ^ R) (a ^ R) (α ^ 2) := by
  have he := pow_le_pow_left₀ hα.le hα' 2
  have ha₀ : 0 < a := ha.symm ▸ pow_pos hα 4
  have hau : a ≤ 1/64 := by
    rw [ha]
    exact (pow_le_pow_left₀ hα.le hα' 4).trans (by norm_num)
  have hu : a ≤ 1 := by linarith only [hau]
  have hn' : H.length * a ≤ 1/16 := by
    apply le_trans _ hn
    exact mul_le_mul_of_nonneg_left
      (ha.le.trans (pow_le_of_le_one hα.le (by linarith only [hα']) (by decide)))
      (Nat.cast_nonneg _)
  have hη : H.length * (2 * α^3) ≤ α^2/8 := by
    linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg α)]
  have hd : a ^ (R+1) ≤ a := pow_le_of_le_one ha₀.le hu (Nat.succ_ne_zero R)
  have ht : H.length * (2 * a ^ (2*R+3)) ≤ a^(R+1) * a^(R+1) := by
    rw [← pow_add, show 2*R+3 = (R+1+(R+1))+1 by omega, pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hn' (pow_nonneg ha₀.le (R+1+(R+1))),
      pow_nonneg ha₀.le (R+1+(R+1))]

  have hp := replace h hs (by linarith only [hη, he]) (pow_pos ha₀ (R+1))
    (by linarith only [hd, hau]) ht
  apply hp.mono
  · rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hn' (pow_nonneg ha₀.le R),
      mul_le_mul_of_nonneg_right hau (pow_nonneg ha₀.le R), pow_nonneg ha₀.le R]
  · rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hau (pow_nonneg ha₀.le R), pow_nonneg ha₀.le R]
  · have ht' : a ≤ α^2/64 := by
      rw [ha]
      linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg α)]
    linarith only [ht', hd, hη, sq_nonneg α]

end History

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {F : ι → History}

private theorem size_limit (ha : PositiveScale l a) {B : ℕ}
    (hl : ∀ᶠ s in l, ((F s).length : ℝ) ≤ window a s ^ B) :
    ∀ᶠ s in l, (F s).length * (a s ^ (1/4:ℝ)) ≤ 1/16 := by
  have ht := (isLittleO_pow_exp_pos_mul_atTop B (by norm_num : (0:ℝ) < 1/4)).comp_tendsto
    ha.window_top
  have hε : 0 < (1/16:ℝ) / exp (1/4) := by positivity
  filter_upwards [ha.pos, hl, ht.bound hε] with s hs hlen he
  rw [Function.comp_apply, Function.comp_apply, Real.norm_of_nonneg (exp_pos _).le] at he
  refine (mul_le_mul_of_nonneg_right (hlen.trans ((le_abs_self _).trans he))
    (Real.rpow_nonneg hs.le _)).trans_eq ?_
  rw [Real.rpow_def_of_pos hs, mul_assoc, ← Real.exp_add, window, show
    (1/4:ℝ) * (1 - log (a s)) + log (a s) * (1/4) = 1/4 by ring]
  exact div_mul_cancel₀ _ (exp_pos _).ne'

/-- Joint log-density formula with an arbitrary error power and
simultaneous control of the density ratio by the square root of a. -/
theorem precise (ha : PositiveScale l a) {B : ℕ}
    (hl : ∀ᶠ s in l, ((F s).length : ℝ) ≤ window a s ^ B)
    (hs : ∀ R : ℕ, ∀ᶠ s in l, (F s).Screen (a s ^ (1-1/4:ℝ)) (a s ^ R))
    (hf : ∀ R : ℕ, ∀ᶠ s in l, (F s).Shield (a s ^ R)) (R : ℕ) :
    ∀ᶠ s in l, (F s).Accurate (a s ^ (1-1/4:ℝ)) (a s ^ R) (a s ^ R) (√(a s)) := by
  have ht : Tendsto (fun s => a s ^ (1/4:ℝ)) l (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)] using
      ha.zero.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1/4))
  filter_upwards [ha.pos, size_limit ha hl, hs (R+1), hf (2*R+3),
    ht.eventually_le_const (by norm_num : (0:ℝ) < 1/8)] with s hp hn hu he hsmall
  have ht₁ : a s ^ (1-1/4:ℝ) = (a s ^ (1/4:ℝ)) ^ 3 := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have ht₂ : √(a s) = (a s ^ (1/4:ℝ)) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le]
    norm_num
  have ht₃ : a s = (a s ^ (1/4:ℝ)) ^ 4 := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  rw [ht₁] at hu
  rw [ht₁, ht₂]
  exact History.precision (Real.rpow_pos_of_pos hp _) hsmall ht₃ hn hu he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
