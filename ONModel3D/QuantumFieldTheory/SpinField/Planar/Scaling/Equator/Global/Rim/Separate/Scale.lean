module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Separate.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting planar columns at two scales -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Separate

variable {R s t : ℝ}

theorem scale (ht : 0 < t) (hs : 0 < s) (hR : s ≤ R) :
    ∃ k : ℕ, 1000*R + 120*(t*s) ≤ k*(t*s) ∧
      ((columns k).card : ℝ) ≤ (41*(2*(1000/t+120)+5)^2)*(R/s)^2 := by
  let u := 1000/t+120
  let d := R/s
  have hu : 0 < u := by unfold u; positivity
  have hd : 1 ≤ d := (one_le_div hs).mpr hR
  have hd' : 0 < d := zero_lt_one.trans_le hd
  let k := ⌈u*d⌉₊
  have h₁ : u*d ≤ k := Nat.le_ceil _
  have h₂ : (k : ℝ) ≤ u*d+1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨k, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ t*s))
    rw [mul_assoc, show d*(t*s) = t*R by
      unfold d
      rw [mul_left_comm, div_mul_cancel₀ _ hs.ne']]
    unfold u
    rw [add_mul, ← mul_assoc _ t R, div_mul_cancel₀ _ ht.ne']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR ht.le)
      (by norm_num))
  rw [columns_card, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 2*(k:ℝ)+3 ≤ (2*u+5)*d by linarith only [h₂, hd]) _) (by norm_num)

theorem expense {p c K U d : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hp : p ≤ U * d^2) (hd : 1 ≤ d) :
    p*c + 3 * (K * (1 + p*c + p*c)) ≤
      (U*c + 3 * (K * (1 + U*c + U*c)))*d^2 := by
  have he := mul_le_mul_of_nonneg_right hp hc
  have h : 1 ≤ d^2 := one_le_pow₀ hd
  calc
    _ ≤ (U*d^2)*c + 3 * (K * (d^2 + (U*d^2)*c + (U*d^2)*c)) :=
      add_le_add he (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add h he) he) hK) (by norm_num))
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Separate
end
