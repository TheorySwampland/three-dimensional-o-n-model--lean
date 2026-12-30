module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The explicit bound for the moments of a logarithm behind several walls,
estimated by a single power. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

theorem growth {k b I M : ℕ} {D : ℝ} (hk : 1 ≤ k) (hb : 2 ≤ b) (hI : I+1 ≤ (b*k)^4) (hM : M ≤ (b*k)^3)
    (hD : 0 ≤ D) (hD' : D ≤ b) :
    (k.factorial:ℝ) + ((I+1:ℝ)^(2*k) * (1 + I * ((2*k).factorial * 2)) + (M:ℝ)^(2*k) * D^(2*k)) ≤
      ((b*k : ℕ):ℝ)^(17*k) := by
  let x : ℝ := (b*k : ℕ)
  have hx : 2 ≤ x := by
    have : 2 ≤ b*k := hb.trans (Nat.le_mul_of_pos_right b hk)
    change (2:ℝ) ≤ ((b*k : ℕ):ℝ)
    exact_mod_cast this
  have h1 : 1 ≤ x := one_le_two.trans hx
  have hkx : (k:ℝ) ≤ x := by
    have : k ≤ b*k := Nat.le_mul_of_pos_left k (by omega)
    change (k:ℝ) ≤ ((b*k : ℕ):ℝ)
    exact_mod_cast this
  have h2k : ((2*k : ℕ):ℝ) ≤ x := by
    have : 2*k ≤ b*k := Nat.mul_le_mul_right k hb
    change ((2*k : ℕ):ℝ) ≤ ((b*k : ℕ):ℝ)
    exact_mod_cast this
  have hbx : D ≤ x := by
    refine hD'.trans ?_
    have : b ≤ b*k := Nat.le_mul_of_pos_right b hk
    change (b:ℝ) ≤ ((b*k : ℕ):ℝ)
    exact_mod_cast this
  have hI' : (I:ℝ)+1 ≤ x^4 := by
    change (I:ℝ)+1 ≤ ((b*k : ℕ):ℝ)^4
    exact_mod_cast hI
  have hM' : (M:ℝ) ≤ x^3 := by
    change (M:ℝ) ≤ ((b*k : ℕ):ℝ)^3
    exact_mod_cast hM
  have f₁ : (k.factorial:ℝ) ≤ x^k := by
    have : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    exact this.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hkx k)
  have f₂ : ((2*k).factorial:ℝ) ≤ x^(2*k) := by
    have : ((2*k).factorial:ℝ) ≤ ((2*k : ℕ):ℝ)^(2*k) := by exact_mod_cast Nat.factorial_le_pow (2*k)
    exact this.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h2k _)
  have mono {m n : ℕ} (h : m ≤ n) : x^m ≤ x^n := pow_le_pow_right₀ h1 h
  have g₁ : (I+1:ℝ)^(2*k) ≤ x^(8*k) :=
    (pow_le_pow_left₀ (by positivity) hI' _).trans_eq (by rw [← pow_mul]; congr 1; ring)
  have g₂ : 1 + (I:ℝ) * ((2*k).factorial * 2) ≤ x^(7*k) := by
    have hp : 1 ≤ x^(2*k) := one_le_pow₀ h1
    have h₁ : 1 + (I:ℝ) * ((2*k).factorial * 2) ≤ (I+1) * (x^(2*k) * 2) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f₂ zero_le_two) (Nat.cast_nonneg (α := ℝ) I)
      nlinarith only [this,hp]
    refine h₁.trans ((mul_le_mul hI' (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity) (by positivity)).trans ?_)
    rw [← pow_succ,← pow_add]
    exact mono (by omega)
  have g₃ : (M:ℝ)^(2*k) * D^(2*k) ≤ x^(8*k) := by
    have h₁ := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hM' (2*k)) (pow_le_pow_left₀ hD hbx (2*k))
      (by positivity) (by positivity)
    refine h₁.trans_eq ?_
    rw [← pow_mul,← pow_add]
    congr 1
    ring
  have g₄ := mul_le_mul g₁ g₂ (by positivity) (by positivity)
  rw [← pow_add] at g₄
  have h₄ : (3:ℝ) * x^(15*k) ≤ x^(17*k) := by
    rw [show 17*k = 2*k+15*k by ring,pow_add]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (show (3:ℝ) ≤ x^2 by nlinarith only [hx]).trans (mono (by omega))
  have m₁ : x^k ≤ x^(15*k) := mono (by omega)
  have m₂ : x^(8*k+7*k) ≤ x^(15*k) := mono (by omega)
  have m₃ : x^(8*k) ≤ x^(15*k) := mono (by omega)
  linarith only [f₁,g₃,g₄,h₄,m₁,m₂,m₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
