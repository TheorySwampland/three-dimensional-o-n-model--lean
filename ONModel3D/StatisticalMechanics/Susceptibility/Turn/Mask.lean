module

public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Far

/-! Summing over the common shift of the two masks restores the entire
contact term and weights each current pair by the normalized overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn

open PhaseDiagram.Threshold (Side Cube)
open Susceptibility.Torus (Edge)
open Window (a c W mass mask gradient)

variable {L : Side} {n : ℕ} (φ : ZMod L.val → ℝ)

theorem mask_product (hn : 0 < n) (e d : Edge L) (b : ℝ) :
    (∑ t, mask (a n) t φ e * mask (c n) t φ d * b) =
      mass L.val n * (W n (d.1 2 - e.1 2) * (gradient φ e * gradient φ d * b)) := by
  rw [← mul_assoc (mass _ _) _ _, ← Window.sum_shift hn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mask, mask]
  ring

theorem sum_mask_contact (hn : 0 < n) (F : Edge L → ℝ) :
    (∑ t, ∑ e, mask (a n) t φ e * mask (c n) t φ e * F e) =
      mass L.val n * ∑ e, gradient φ e ^ 2 * F e := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mask_product φ hn, sub_self, Window.W_zero _ hn, one_mul, sq]

theorem sum_mask_pair (hn : 0 < n) (F : Edge L → Edge L → ℝ) :
    (∑ t, ∑ e, ∑ d, mask (a n) t φ e * mask (c n) t φ d * F e d) =
      mass L.val n * ∑ e, ∑ d, W n (d.1 2 - e.1 2) * (gradient φ e * gradient φ d * F e d) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => mask_product φ hn e d _

variable {N : ℕ+} {D : ℝ} (A : Frame N (Cube L) (Edge L) D)
  (f : Cube L → ℝ) (p q : Fin N)

/-- Angle cost in the two masks, times the total mass of the inner hat. -/
theorem sum_mixed (hn : 0 < n) :
    (∑ t, mixed A f p q (mask (a n) t φ) (mask (c n) t φ)) =
      mass L.val n * (P A f p q (gradient φ) + far A f p q φ n) := by
  unfold mixed
  rw [Finset.sum_sub_distrib, sum_mask_contact φ hn, sum_mask_pair φ hn,
    ← mul_sub, P_eq, far_eq,
    show ∀ a b c : ℝ, a - b + c = a - (b - c) by intros; ring]
  congr 2
  simp only [← Finset.sum_sub_distrib, corr]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => by ring

/-- Polarized difference, including both far current terms with their signs. -/
theorem polar_mask (hn : 0 < n) :
    (∑ t, polar A f (mask (a n) t φ) (mask (c n) t φ)) / mass L.val n =
      gap A f (gradient φ) + far A f A.i A.j φ n - far A f A.k A.j φ n := by
  simp only [polar_eq, Finset.sum_sub_distrib, sum_mixed φ A f _ _ hn]
  rw [← mul_sub, mul_div_cancel_left₀ _ (Window.mass_pos L.val hn).ne', gap]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn
end
