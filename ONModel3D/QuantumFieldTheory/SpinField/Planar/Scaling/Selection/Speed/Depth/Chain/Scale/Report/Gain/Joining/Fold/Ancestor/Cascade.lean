module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Zero-order contractions allow a polynomial time cost. Every higher-order contribution decreases the degree before another time interval is traversed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset Real

variable {k d n t : ℕ} {E C : ℝ} {u : ℕ → ℕ → ℝ}

theorem cascade (hE : 0 ≤ E) (hC : 0 ≤ C)
    (h : ∀ i ≤ k, ∀ j ≤ n, ∀ B : ℝ, 0 ≤ B →
      (∀ l < i, ∀ s < j, u l s ≤ B) → u i j ≤ E + C * j * B)
    (hd : d ≤ k) (ht : t ≤ n) : u d t ≤ E * (1 + C * n)^d := by
  induction d using Nat.strong_induction_on generalizing t with
  | ind d ih =>
    cases d with
    | zero =>
      simpa only [mul_zero,add_zero,pow_zero,mul_one] using
        h 0 hd t ht 0 le_rfl (fun _ hl => (Nat.not_lt_zero _ hl).elim)
    | succ d =>
      have ha : 1 ≤ 1 + C * n := le_add_of_nonneg_right (by positivity)
      have hb : 0 ≤ E * (1 + C * n)^d := by positivity
      refine (h (d+1) hd t ht _ hb ?_).trans ?_
      · intro i hi j hj
        exact (ih i hi (hi.le.trans hd) (hj.le.trans ht)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (Nat.le_of_lt_succ hi)) hE)
      have hx : E ≤ E * (1 + C * n)^d := le_mul_of_one_le_right hE (one_le_pow₀ ha)
      have hy := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hC) hb
      rw [pow_succ]
      linarith only [hx,hy]

theorem accumulate (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hz : ∀ i ≤ k, u i 0 = 0)
    (h : ∀ i ≤ k, ∀ j < n, ∀ B : ℝ, 0 ≤ B →
      (∀ l < i, u l j ≤ B) → u i (j+1) ≤ u i j + E + C * B)
    (hd : d ≤ k) (ht : t ≤ n) :
    u d t ≤ n * E * (1 + C * n)^d := by
  refine cascade (mul_nonneg (Nat.cast_nonneg n) hE) hC ?_ hd ht
  intro i hi j hj B hB hb
  have hs : u i j ≤ j * E + C * j * B := by
    induction j with
    | zero => simp only [hz i hi, Nat.cast_zero,zero_mul,mul_zero,add_zero,le_refl]
    | succ j ih =>
      have he := ih (Nat.le_of_succ_le hj) (fun l hl t ht => hb l hl t (Nat.lt_succ_of_lt ht))
      have hf := h i hi j hj B hB fun l hl => hb l hl j (Nat.lt_succ_self j)
      rw [Nat.cast_succ]
      linarith only [he,hf]
  exact hs.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hE) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
