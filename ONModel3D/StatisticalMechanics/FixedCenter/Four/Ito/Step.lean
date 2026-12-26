module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Continuity
import Mathlib.Tactic

/-! Uniform second moments of the two terms indexed by the time slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Scalar ι} {V : Vector ι}
    {b C s ε K : ℝ} {n : ℕ} {j : Fin (2*n)}

def variation (d C : ℝ) := d * (d * (2*C))

namespace Control

variable (h : Control b f V C)
include h

theorem coefficient_le (hs : s ∈ slab b) (x : State ι) (i l : ι) :
    |coefficient f V s x i l| ≤ 2*C := by
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [h.first s hs x i l, h.second s hs x i l, h.nonneg]

theorem centered_le (hs : s ∈ slab b) {Δ : ℝ} (hd : 0 ≤ Δ) (x y : State ι) :
    |centered Δ (coefficient f V s x) y| ≤
      envelope (variation (Fintype.card ι) C) 0 Δ ‖y‖ := by
  simp only [envelope, zero_mul, add_zero, variation, mul_assoc]
  refine abs_sum_bound fun i => abs_sum_bound fun l => ?_
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul (h.coefficient_le hs x i l) (innovation_bound hd i l y)
    (abs_nonneg _) (mul_nonneg two_pos.le h.nonneg)

variable (hb : 0 < b) (hn : 0 < n) (h1 : size b n ≤ 1)
include hb hn h1

theorem fluctuation_moment (hj : j ∈ later n) :
    SecondMoment (law (2*n) ι (size b n)) (fluctuation f V b n j)
      (leading ι (variation (Fintype.card ι) C) * size b n ^ 2) := by
  have hs := (time_mem hb hn hj).1
  have hd := (size_pos hb hn).le
  simpa only [trailing, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_mul, add_zero] using increment_bound j hd h1
      (h.continuous_fluctuation hs).measurable (fun W => h.centered_le hs hd (X W j.val) (W j))

theorem rest_moment (m : Modulus b f V ε K) (hj : j ∈ later n) :
    SecondMoment (law (2*n) ι (size b n)) (rest f V b n j)
      ((leading ι (small (Fintype.card ι) * ε) + trailing ι (large (Fintype.card ι) C K) *
        size b n) * size b n ^ 2) := by
  obtain ⟨hs,ht⟩ := time_mem hb hn hj
  rw [time_succ] at ht
  have hd := (size_pos hb hn).le
  exact increment_bound j hd h1 (h.continuous_rest hs ht).measurable
    (fun W => remainder_bound h m hs ht hd (X W j.val) (W j))

end Control

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
