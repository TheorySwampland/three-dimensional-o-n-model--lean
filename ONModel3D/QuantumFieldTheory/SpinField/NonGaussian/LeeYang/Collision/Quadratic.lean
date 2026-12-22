module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision.Change

/-! At any sample size that retains at least half the independent mass, the relative fourth-order deficit is bounded by a constant over the sample size squared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision

open Polynomial Filter
open scoped Topology
variable {I : Type} [DecidableEq I] {w : I → ℝ} {S : Finset I} {i : I} {k n : ℕ}

variable {f g : ℕ → ℝ} {s e : ℝ}

/-- If fewer than half the tuples are lost, the number of samples
times the square root of the collision probability is bounded. -/
theorem frequency {p d a : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (hp' : p ≤ s)
    (hd : 0 ≤ d) (hn : 2 ≤ n) (ha : s^n ≤ 2*a)
    (hb : (n:ℝ)*(n-1)*d*a ≤ 2*p*(p + (n:ℝ)*Real.sqrt d)*(p^n-a))
    (hc : a ≤ p^n) :
    (n:ℝ) * Real.sqrt d ≤ 6*s := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ht := pow_le_pow_left₀ hp hp' n
  have ha' : 0 < a := by linarith only [ha,pow_pos hs n]
  have h₁ : (n:ℝ)*(n-1)*d ≤ 2*s*(s + (n:ℝ)*Real.sqrt d) := by
    apply le_of_mul_le_mul_right _ ha'
    refine hb.trans ?_
    have ht' := show p^n-a ≤ a by linarith only [ha,ht]
    refine mul_le_mul ?_ ht' (sub_nonneg.mpr hc) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp' zero_le_two)
      (add_le_add hp' le_rfl) (by positivity) (by positivity)
  by_contra! h
  have he := Real.sq_sqrt hd
  have hu : ((n:ℝ)*Real.sqrt d)^2 = (n:ℝ)^2*d := by rw [mul_pow,he]
  have hl := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hn')) hd
  have hv := mul_pos (sub_pos.mpr h) (show 0 < (n:ℝ)*Real.sqrt d + 2*s by positivity)
  linarith only [h₁,hu,hl,hv,sq_nonneg s]

theorem first_half {D : ℕ → ℝ} {k : ℕ} (hs : 0 < s) (hd : 0 ≤ variance D)
    (hb : 2*(s^(k+2) - D (k+2)) ≤
      ((k:ℝ)+2)*((k:ℝ)+1)*variance D*s^k)
    (ht : 2*((k:ℝ)+2)^2 * variance D ≤ s^2) :
    3*s^(k+2) ≤ 4*D (k+2) := by
  have hu := mul_le_mul_of_nonneg_right ht (pow_pos hs k).le
  have hl := mul_nonneg (mul_nonneg (by positivity : 0 ≤ (k:ℝ)+2) hd) (pow_pos hs k).le
  rw [pow_add] at hb ⊢
  linarith only [hu,hl,hb]

theorem Comparison.second_half (h : Comparison f g s e) (hs : 0 < s)
    (hf : 3*s^n ≤ 4 * Collision.double f n) (he : 4*(n:ℝ)*e ≤ s) :
    s^n ≤ 2 * Collision.double g n := by
  apply le_of_mul_le_mul_left _ hs
  linarith only [h.double n,mul_le_mul_of_nonneg_left hf hs.le,
    mul_le_mul_of_nonneg_right he (pow_pos hs n).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision
end
