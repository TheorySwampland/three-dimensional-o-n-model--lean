module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Factorial.Definition
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At depth `⌈3*n/4⌉₊`, the normalized derivative budget grows as
a power of the word-length factorial with exponent `15/16`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion

open Finset

private theorem budget_div {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) {n i k : ℕ}
    (hn : 0 < n) (hik : i ≤ k) (hkn : k ≤ n) :
    budget A B n i / (i.factorial : ℝ) ≤
      (A * (2*B)^2)^n * (n : ℝ)^((k:ℝ)*5/4) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB1 : (1 : ℝ) ≤ 2*B := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hf0 : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have hi : (i : ℝ) ≤ n := by exact_mod_cast hik.trans hkn
  have hf : (i.factorial : ℝ) ≤ (n:ℝ)^i := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hi i)
    exact_mod_cast Nat.factorial_le_pow i
  have he : (n:ℝ)^((i:ℝ)*5/4) = (n:ℝ)^i * ((n:ℝ)^i)^(1/4:ℝ) := by
    rw [show (i:ℝ)*5/4 = (i:ℝ) + (i:ℝ)*(1/4) by ring,
      Real.rpow_add hn0, Real.rpow_mul hn0.le, Real.rpow_natCast]
  have hexp : (i:ℝ)*5/4 ≤ (k:ℝ)*5/4 := by
    have : (i:ℝ) ≤ k := by exact_mod_cast hik
    linarith
  calc
    _ = A^n * (2*B)^(i+n) * (n:ℝ)^i * (i.factorial : ℝ)^(1/4:ℝ) := by
      unfold budget
      rw [show (5/4:ℝ) = 1/4 + 1 by norm_num, Real.rpow_add hf0, Real.rpow_one]
      simp only [← mul_assoc, mul_div_cancel_right₀ _ hf0.ne']
    _ = A^n * (2*B)^(i+n) * ((n:ℝ)^i * (i.factorial : ℝ)^(1/4:ℝ)) := by ring
    _ ≤ A^n * (2*B)^(i+n) * (n:ℝ)^((k:ℝ)*5/4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ (n:ℝ)^i * ((n:ℝ)^i)^(1/4:ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hf0.le hf (by norm_num)) (by positivity)
        _ = (n:ℝ)^((i:ℝ)*5/4) := he.symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 hexp
    _ ≤ (A^n * (2*B)^(2*n)) * (n:ℝ)^((k:ℝ)*5/4) := by
      gcongr
      omega
    _ = _ := by rw [mul_pow A ((2*B)^2), ← pow_mul]

private theorem cast_le_two_pow (n : ℕ) : (n:ℝ) ≤ (2:ℝ)^n := by
  exact_mod_cast (Nat.choose_one_right n) ▸ Nat.choose_le_two_pow n 1

private theorem power_factorial (n : ℕ) (hn : 0 < n)
    {k : ℕ} (hk : (k:ℝ) ≤ (3:ℝ)*n/4 + 1) :
    (n:ℝ)^((k:ℝ)*5/4) ≤ (4 * Real.exp 1)^n * (n.factorial:ℝ)^(15/16:ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn4 : (n:ℝ)^(5/4:ℝ) ≤ (4:ℝ)^n := by
    calc
      _ ≤ (n:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n:ℝ)^2 := by rw [Real.rpow_two]
      _ ≤ ((2:ℝ)^n)^2 := pow_le_pow_left₀ hn0.le (cast_le_two_pow n) 2
      _ = _ := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hpow : (n:ℝ)^n ≤ Real.exp 1 ^ n * (n.factorial:ℝ) := by
    have hp := Real.pow_div_factorial_le_exp (n:ℝ) hn0.le n
    exact (div_le_iff₀ (by positivity)).mp (hp.trans_eq (by rw [← Real.exp_natCast_mul, mul_one]))
  have hfac : ((n:ℝ)^n)^(15/16:ℝ) ≤ Real.exp 1 ^ n * (n.factorial:ℝ)^(15/16:ℝ) := by
    calc
      _ ≤ (Real.exp 1 ^ n * (n.factorial:ℝ))^(15/16:ℝ) :=
        Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      _ = (Real.exp 1 ^ n)^(15/16:ℝ) * (n.factorial:ℝ)^(15/16:ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (one_le_pow₀ he1) (by norm_num)) (by positivity)
  calc
    _ ≤ (n:ℝ)^((5/4:ℝ) + n*(15/16:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    _ = (n:ℝ)^(5/4:ℝ) * ((n:ℝ)^n)^(15/16:ℝ) := by
      rw [Real.rpow_add hn0, Real.rpow_mul hn0.le, Real.rpow_natCast]
    _ ≤ (4:ℝ)^n * (Real.exp 1 ^ n * (n.factorial:ℝ)^(15/16:ℝ)) :=
      mul_le_mul hn4 hfac (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, mul_assoc]

theorem factorial_bound {A B Δ : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hd : Δ < 3/4) :
    ∃ D > (0:ℝ), ∀ n : ℕ, 0 < n →
      let k := ⌈(3:ℝ)*n/4⌉₊
      let M := budget A B n
      (∑ i ∈ Finset.range k, M i / (i.factorial : ℝ)) +
        M k / ((k-1).factorial : ℝ) / ((k:ℝ)-Δ*n) ≤ D^n * (n.factorial:ℝ)^(15/16:ℝ) := by
  let c := 3/4-Δ
  let C := A * (2*B)^2
  have hc : 0 < c := sub_pos.mpr hd
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hC : 0 < C := by unfold C; positivity
  refine ⟨(2*(1+c⁻¹))*C*(4*Real.exp 1), by positivity, ?_⟩
  intro n hn k M
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (3:ℝ)*n/4 ≤ k := Nat.le_ceil _
  have hk1 : 0 < k := by
    exact_mod_cast (show (0:ℝ) < k by linarith)
  have hk2 : k ≤ n := Nat.ceil_le.mpr (by linarith)
  have hk3 : (k:ℝ) ≤ (3:ℝ)*n/4+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk2
  have hgap : c*n ≤ (k:ℝ)-Δ*n := by dsimp [c]; linarith
  have hgap0 : 0 < (k:ℝ)-Δ*n := (mul_pos hc hn0).trans_le hgap
  let U := (n:ℝ)^((k:ℝ)*5/4)
  have hU : 0 ≤ U := by unfold U; positivity
  have hb (i : ℕ) (hi : i ≤ k) : M i / (i.factorial:ℝ) ≤ C^n * U :=
    budget_div hA hB hn hi hk2
  have hsum : (∑ i ∈ range k, M i / (i.factorial : ℝ)) ≤ n * (C^n * U) := by
    calc
      _ ≤ ∑ _i ∈ range k, C^n * U := sum_le_sum fun i hi ↦ hb i (Nat.le_of_lt (mem_range.mp hi))
      _ = (k:ℝ) * (C^n * U) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hkn (by positivity)
  have hratio : (k:ℝ) / ((k:ℝ)-Δ*n) ≤ c⁻¹ := by
    apply (div_le_iff₀ hgap0).mpr
    calc
      _ ≤ (n:ℝ) := hkn
      _ = c⁻¹ * (c*n) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by positivity)
  have hfact : (k.factorial:ℝ) = (k:ℝ) * ((k-1).factorial:ℝ) := by
    exact_mod_cast (show k.factorial = k * (k-1).factorial by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk1.ne'
      rw [hj]
      simp [Nat.factorial_succ])
  have htail : M k / ((k-1).factorial:ℝ) / ((k:ℝ)-Δ*n) ≤ c⁻¹ * (C^n * U) := by
    calc
      _ = (M k / (k.factorial:ℝ)) * ((k:ℝ) / ((k:ℝ)-Δ*n)) := by
        rw [hfact]
        have hk0' : (k:ℝ) ≠ 0 := by exact_mod_cast hk1.ne'
        field_simp
      _ ≤ (C^n * U) * c⁻¹ :=
        mul_le_mul (hb k le_rfl) hratio (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  have hlarge : 1 ≤ 1+c⁻¹ := by linarith [inv_pos.mpr hc]
  have hcount : (n:ℝ) + c⁻¹ ≤ (2*(1+c⁻¹))^n := by
    calc
      _ ≤ (n:ℝ)*(1+c⁻¹) := by nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (inv_pos.mpr hc).le]
      _ ≤ (2:ℝ)^n * (1+c⁻¹) := mul_le_mul_of_nonneg_right (cast_le_two_pow n) (by positivity)
      _ ≤ (2:ℝ)^n * (1+c⁻¹)^n :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hlarge hn.ne') (by positivity)
      _ = _ := (mul_pow _ _ _).symm
  calc
    _ ≤ n * (C^n * U) + c⁻¹ * (C^n * U) := add_le_add hsum htail
    _ = ((n:ℝ) + c⁻¹) * (C^n * U) := by rw [add_mul]
    _ ≤ (2*(1+c⁻¹))^n * (C^n * ((4*Real.exp 1)^n * (n.factorial:ℝ)^(15/16:ℝ))) :=
      mul_le_mul hcount (mul_le_mul_of_nonneg_left (power_factorial n hn hk3) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by simp only [mul_pow]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion
