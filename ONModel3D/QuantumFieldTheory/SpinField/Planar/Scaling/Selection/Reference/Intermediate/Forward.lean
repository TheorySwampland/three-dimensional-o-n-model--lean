module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Intermediate.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A short final stretch of ordinary forward transport preserves a
strict decay factor. This leaves the terminal condition of the first
response free once the intermediate depth has been reached. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Intermediate

open Filter

variable {C η : ℝ} {k m n j d : ℕ} {e : ℕ → ℝ}

/-- Choose the fraction using the coarse bound and the desired
remaining decay. -/
theorem fraction (C : ℝ) (hη : 0 < η) (hs : η < 1) :
    ∃ k : ℕ, 0 < k ∧ 2*C*η^k ≤ η := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hη.le hs).const_mul (2*C)
  rw [mul_zero] at ht
  exact ((eventually_gt_atTop 0).and (ht.eventually_le_const hη)).exists

private theorem grow (hc : 1 ≤ C) (hη : 0 ≤ η) (hs : η ≤ 1) (h0 : e n ≤ C * (η^2)^n)
    (hf : ∀ i, n ≤ i → i < m → e (i+1) ≤ C * (e i + (η^2)^i)) (hd : n+d ≤ m) :
    e (n+d) ≤ C * (2*C)^d * (η^2)^n := by
  have hc' := zero_le_one.trans hc
  induction d with
  | zero => simpa using h0
  | succ d ih =>
    have he := ih (by omega)
    have hn : (η^2)^(n+d) ≤ C * (2*C)^d * (η^2)^n := by
      refine (pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ hη hs)
        (Nat.le_add_right n d)).trans ?_
      exact le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (by linarith)))
    rw [← Nat.add_assoc]
    refine (hf _ (Nat.le_add_right n d) (by omega)).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add he hn) hc').trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

private theorem absorb (hc : 1 ≤ C) (hη : 0 ≤ η) (hs : η ≤ 1)
    (hk : 2*C*η^k ≤ η) (hd : k*d ≤ n) :
    C * (2*C)^d * (η^2)^n ≤ C * η^(n+d) := by
  have hc' := zero_le_one.trans hc
  have ht : (2*C)^d * η^n ≤ η^d := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hη hs hd)
      (pow_nonneg (show 0 ≤ 2*C by positivity) d)).trans ?_
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hk _
  rw [pow_add, ← pow_mul, two_mul n, pow_add]
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hc' (pow_nonneg hη n))]

theorem forward (hc : 1 ≤ C) (hη : 0 ≤ η) (hs : η ≤ 1) (hk : 2*C*η^k ≤ η)
    (h0 : ∀ i ≤ stop k m, e i ≤ C * (η^2)^i)
    (hf : ∀ i, stop k m ≤ i → i < m → e (i+1) ≤ C * (e i + (η^2)^i))
    (hj : j ≤ m) : e j ≤ C * η^j := by
  by_cases h : j ≤ stop k m
  · exact (h0 _ h).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) (sq_le hη hs) _) (zero_le_one.trans hc))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
  have hd : d ≤ tail k m := by have := add k m; omega
  exact (grow hc hη hs (h0 _ le_rfl) hf hj).trans
    (absorb hc hη hs hk ((Nat.mul_le_mul_left k hd).trans (ratio k m)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Intermediate
