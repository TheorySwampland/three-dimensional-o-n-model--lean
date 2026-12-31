module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Budget
import Mathlib.Tactic.FieldSimp

/-! Choose the order of the sparse difference after the moment order.
The ratio of scales is allowed to depend on the moment order and on the
requested contraction. For all orders from 128 on, the same slope 95/32
leaves room on both sides of the sparse-array estimate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment

open QuantumFieldTheory.SpinField Planar
open Stress.Fixed.Construction.Displacement.Odd (count count_eq)

private theorem count_lower {u k : ℕ} (hu : 1 ≤ u) (hk : 128 ≤ k+1) :
    (u:ℝ)^(1523*(k+1)+1) ≤ count (u^512)^k := by
  have ha : (1:ℝ) ≤ u := by exact_mod_cast hu
  rw [count_eq,Nat.cast_pow]
  calc
    _ ≤ (u:ℝ)^(512*(3*k):ℕ) := pow_le_pow_right₀ ha (by omega)
    _ = (((u:ℝ)^512)^3)^k := by rw [pow_mul,pow_mul]
    _ ≤ _ := by
      have : 0 ≤ (u:ℝ)^512 := by positivity
      exact pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ this (by linarith only [this]) _) _

private theorem amount {u : ℝ} (hu : 1 ≤ u) (P : ℕ) :
    ((u^513)^((95:ℝ)/32))^P ≤ u^(1523*P) := by
  rw [pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [← Real.rpow_natCast_mul (by linarith only [hu] : 0 ≤ u),
    ← Real.rpow_natCast u 1523]
  exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num)

set_option exponentiation.threshold 520 in
theorem ratio {η B : ℝ} (hη : 0 < η) (F k : ℕ) (hk : 128 ≤ k+1) :
    ∃ K d : ℕ, ∃ δ : ℝ, 16 ≤ K ∧ 1 ≤ d ∧ 0 < δ ∧
      B*δ ≤ (η * (K:ℝ)^(-(95/32:ℝ)))^(k+1) ∧ 1 ≤ δ*count d^k ∧
      ∀ r : ℕ, 2*(F*(d*r)) ≤ K*r ∧
        ((d*r : ℕ):ℝ)^(1523*(k+1)+1) ≤ δ * ((K*r : ℕ):ℝ)^(1523*(k+1)+1) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B / η^(k+1))
  let u := max n (2*F+16)
  have hu : 16 ≤ u := le_trans (by omega : 16 ≤ 2*F+16) (le_max_right ..)
  have ht : 2*F ≤ u := le_trans (Nat.le_add_right ..) (le_max_right ..)
  have hK : 16 ≤ u^513 := hu.trans (le_self_pow₀ (by omega) (by decide))
  have hd : 1 ≤ u^512 := one_le_pow₀ (by omega)
  have hu' : 0 < (u:ℝ) := Nat.cast_pos.mpr (by omega)
  have hv : B ≤ (u:ℝ) * η^(k+1) := (div_le_iff₀ (by positivity : 0 < η^(k+1))).mp
    (hn.le.trans (Nat.cast_le.mpr (le_max_left ..)))
  refine ⟨u^513,u^512,((u:ℝ)^(1523*(k+1)+1))⁻¹,hK,hd,by positivity,?_,?_,?_⟩
  · rw [mul_pow,Nat.cast_pow,Real.rpow_neg (by positivity),inv_pow,pow_succ]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hv (by positivity)
      _ = η^(k+1) * ((u:ℝ)^(1523*(k+1)))⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (amount (by exact_mod_cast (show 1 ≤ u by omega)) (k+1)))
        (by positivity)
  · exact (one_le_inv_mul₀ (by positivity)).mpr (count_lower (by omega) hk)
  intro r
  have hpow : u^513 = u*u^512 := pow_succ' u 512
  rw [hpow]
  constructor
  · rw [Nat.mul_assoc u,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ht
  · rw [Nat.mul_assoc u,Nat.cast_mul u,mul_pow]
    exact le_of_eq (by rw [inv_mul_cancel_left₀ (by positivity : (u:ℝ)^(1523*(k+1)+1) ≠ 0)])

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment
