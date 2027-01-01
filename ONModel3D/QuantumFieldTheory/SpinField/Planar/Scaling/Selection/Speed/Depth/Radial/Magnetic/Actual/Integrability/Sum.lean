module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Interpolate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Restore every radius above the first useful panel.
The loss of one power is independent of the test moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Finset Real

variable {N M i d s t : ℕ} {B C D c a : ℝ}

theorem accumulate (hc : 0 < c) (ha : 0 < a) (ha' : a ≤ 1) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (h : M ≤ s) (u : ℕ → ℝ)
    (h₀ : ∀ i, M ≤ i → i ≤ s → |u i| ≤ D*(1+(i:ℝ))^d*(a^(t+1)*B))
    (h₁ : ∀ i, M ≤ i → i < s → |u (i+1)-u i| ≤ D*(1+((i+1:ℕ):ℝ))^d*(exp (-(c*i))*B)) :
    |u s| ≤ D*overhead d t c*(1+(M:ℝ))^d*(a^t*B) := by
  let e := decay c t
  let b := a^t*B
  have hb : 0 ≤ b := by unfold b; positivity
  have hi (i : ℕ) (hi : i ∈ Ico M s) :
      |u (i+1)-u i| ≤ (2*D*2^d*b)*((1+(i:ℝ))^d*exp (-(e*i))) := by
    obtain ⟨hm,hs⟩ := mem_Ico.mp hi
    have hv : 1+((i+1:ℕ):ℝ) ≤ 2*(1+(i:ℝ)) := by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) i]
    have hp : D*(1+((i+1:ℕ):ℝ))^d ≤ D*2^d*(1+(i:ℝ))^d := by
      rw [mul_assoc,← mul_pow]; gcongr
    have hp' : D*(1+(i:ℝ))^d ≤ D*2^d*(1+(i:ℝ))^d :=
      le_trans (by gcongr; omega) hp
    refine (interpolate ha hB (D := 2*(D*2^d*(1+(i:ℝ))^d))
      (t := t) (c := c) (i := i) (by positivity) ?_ ?_).trans_eq (by unfold e b; ring)
    · rw [two_mul,add_mul]
      exact (abs_sub _ _).trans (add_le_add
        ((h₀ _ (by omega) hs).trans (mul_le_mul_of_nonneg_right hp (by positivity)))
        ((h₀ _ hm hs.le).trans (mul_le_mul_of_nonneg_right hp' (by positivity))))
    exact (h₁ _ hm hs).trans (mul_le_mul_of_nonneg_right
      (hp.trans (le_mul_of_one_le_left (by positivity) one_le_two)) (by positivity))
  have hu := (abs_sum_le_sum_abs (fun i => u (i+1)-u i) (Ico M s)).trans (sum_le_sum hi)
  rw [sum_Ico_sub u h,← mul_sum] at hu
  have hw := hu.trans (mul_le_mul_of_nonneg_left (Reverse.mass_bound (decay_pos hc t) d _)
    (by positivity))
  have hM : |u M| ≤ D*(1+(M:ℝ))^d*b := by
    refine (h₀ M le_rfl h).trans ?_
    unfold b
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hB) (by positivity)
    exact pow_le_pow_of_le_one ha.le ha' (Nat.le_succ _)
  have hj := (abs_sub_le (u s) (u M) 0)
  rw [sub_zero,sub_zero] at hj
  refine (hj.trans (add_le_add hw hM)).trans ?_
  have hp : 1 ≤ (1+(M:ℝ))^d := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  refine le_trans (add_le_add
    (le_mul_of_one_le_right (mul_nonneg (by positivity) (Reverse.mass_nonneg ..)) hp)
    le_rfl) ?_
  unfold b overhead
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
