module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Cost
public import Mathlib.Data.Nat.Dist
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Width

/-! On the late logarithmic mesh, the speed cost at any bounded
integer offset is controlled by the cost at the observation step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed

open Filter

variable {H : ℝ → ℝ} {ℓ β : ℝ}

theorem Envelope.near_cost (hH : Envelope H ℓ) (s₀ : ℝ) (hℓ : 0 < ℓ)
    (hβ : 0 < β) (hb : β < 1) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ i, Nat.dist n i ≤ k →
      cost H β s₀ ℓ i ≤ C * cost H β s₀ ℓ n := by
  obtain ⟨K,hK,hcomp⟩ := hH.compare
  obtain ⟨L,hL⟩ := eventually_atTop.mp (Equator.Peak.eventually_slow hβ hb zero_lt_one)
  have hslow := hL L le_rfl
  let t := time s₀ ℓ
  let w := cost H β s₀ ℓ
  let C := max K (Real.exp ℓ)
  have hC : 1 ≤ C := hK.trans (le_max_left _ _)
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have ht (j : ℕ) : t (j+1) = t j + ℓ := time_succ s₀ ℓ j
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_time s₀ hℓ).eventually
      (hcomp.and ((eventually_ge_atTop L).and (eventually_ge_atTop 0))))
  have hstep (j : ℕ) (hj : N ≤ j) : w (j+1) ≤ C * w j ∧ w j ≤ C * w (j+1) := by
    have hle : t j ≤ t (j+1) := by rw [ht]; exact le_add_of_nonneg_right hℓ.le
    have hwindow := (hN j hj).1 (t (j+1)) ⟨hle,(ht j).le⟩
    have hlate := (hN j hj).2
    have hback := hslow (t j) hlate.1 (t (j+1)) (hlate.1.trans hle)
    rw [Equator.Peak.weight, ht, abs_sub_comm, add_sub_cancel_left, abs_of_nonneg hℓ.le,
      neg_one_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hback
    rw [← ht j] at hback
    have hforward := error_antitone hβ hlate.2 (hlate.2.trans hle) hle
    change H (t (j+1)) + error β (t (j+1)) ≤ C * (H (t j) + error β (t j)) ∧
      H (t j) + error β (t j) ≤ C * (H (t (j+1)) + error β (t (j+1)))
    rw [mul_add, mul_add]
    exact ⟨add_le_add (hwindow.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hH.nonneg _)))
        (hforward.trans (le_mul_of_one_le_left (error_pos _ _).le hC)),
      add_le_add (hwindow.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hH.nonneg _)))
        (hback.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (error_pos _ _).le))⟩
  have hshift (j : ℕ) (hj : N ≤ j) (d : ℕ) :
      w (j+d) ≤ C^d * w j ∧ w j ≤ C^d * w (j+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hs := hstep (j+d) (by omega)
      constructor
      · calc
          w (j+(d+1)) ≤ C * w (j+d) := hs.1
          _ ≤ C * (C^d * w j) := mul_le_mul_of_nonneg_left ih.1 hC₀.le
          _ = C^(d+1) * w j := by rw [pow_succ', mul_assoc]
      · calc
          w j ≤ C^d * w (j+d) := ih.2
          _ ≤ C^d * (C * w (j+d+1)) := mul_le_mul_of_nonneg_left hs.2 (pow_nonneg hC₀.le _)
          _ = C^(d+1) * w (j+(d+1)) := by rw [pow_succ, mul_assoc, Nat.add_assoc]
  refine ⟨C^k, pow_pos hC₀ _, ?_⟩
  filter_upwards [eventually_ge_atTop (N+k)] with n hn
  intro i hi
  have hiN : N ≤ i := by have := Nat.dist_tri_left' n i; omega
  change w i ≤ C^k * w n
  rcases le_total n i with hni | hin
  · rw [Nat.dist_eq_sub_of_le hni] at hi
    have hs := (hshift n (by omega) (i-n)).1
    rw [Nat.add_sub_of_le hni] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hi) (hH.cost_nonneg _ _ _))
  · rw [Nat.dist_eq_sub_of_le_right hin] at hi
    have hs := (hshift i hiN (n-i)).2
    rw [Nat.add_sub_of_le hin] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hi) (hH.cost_nonneg _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
end
