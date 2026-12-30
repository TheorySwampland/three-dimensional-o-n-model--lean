module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Budget

/-! Choose one ratio of scales so that both errors decay faster than the required power. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd (sparse sparse_apply count count_pos count_one
  count_eq reach cell cell_inside cell_separated)
open Stress.Fixed.Construction.Displacement.Posterior (Local)
open Detect.Displacement.Posterior (normMoment normMoment_nonneg Costs)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero shift_sub)

private theorem power_eq (K : ℕ) :
    ((K:ℝ)^(-(95/32:ℝ)))^128 = ((K:ℝ)^380)⁻¹ := by
  have hv : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
  rw [Real.rpow_neg hv,inv_pow,← Real.rpow_mul_natCast hv,
    show (95/32:ℝ) * (↑(128:ℕ) : ℝ) = ↑(380:ℕ) by norm_num,
    Real.rpow_natCast]

private theorem count_power {u : ℕ} (hu : 1 ≤ u) :
    (u:ℝ)^(513*380+1:ℕ) ≤ count (u^512)^127 := by
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  rw [count_eq,Nat.cast_pow]
  calc
    _ ≤ (u:ℝ)^(512 * (3*127):ℕ) := pow_le_pow_right₀ hu' (by omega)
    _ = (((u:ℝ)^512)^3)^127 := by rw [pow_mul,pow_mul]
    _ ≤ _ := by
      have : 0 ≤ (u:ℝ)^512 := by positivity
      exact pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ this (by linarith only [this]) _) _

set_option exponentiation.threshold 520 in
theorem select {η B : ℝ} (hη : 0 < η) (F : ℕ) :
    ∃ K d : ℕ, ∃ δ : ℝ, 16 ≤ K ∧ 1 ≤ d ∧ 0 < δ ∧
      B*δ ≤ (η * (K:ℝ)^(-(95/32:ℝ)))^128 ∧ 1 ≤ δ*count d^127 ∧
      ∀ r : ℕ, 2*(F*(d*r)) ≤ K*r ∧
        ((d*r : ℕ):ℝ)^(513*380+1:ℕ) ≤ δ * ((K*r : ℕ):ℝ)^(513*380+1:ℕ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B / η^128)
  let u := max n (2*F+16)
  have hu : 16 ≤ u := le_trans (by omega : 16 ≤ 2*F+16) (le_max_right ..)
  have ht : 2*F ≤ u := le_trans (Nat.le_add_right ..) (le_max_right ..)
  have hK : 16 ≤ u^513 := hu.trans (le_self_pow₀ (by omega) (by decide))
  have hd : 1 ≤ u^512 := one_le_pow₀ (by omega)
  have hu' : 0 < (u:ℝ) := Nat.cast_pos.mpr (by omega)
  have hv : B ≤ (u:ℝ) * η^128 := (div_le_iff₀ (by positivity : 0 < η^128)).mp
    (hn.le.trans (Nat.cast_le.mpr (le_max_left ..)))
  refine ⟨u^513,u^512,((u:ℝ)^(513*380+1:ℕ))⁻¹,hK,hd,by positivity,?_,?_,?_⟩
  · rw [mul_pow,power_eq,Nat.cast_pow,← pow_mul,pow_succ]
    exact (mul_le_mul_of_nonneg_right hv (by positivity :
      0 ≤ ((u:ℝ)^(513*380:ℕ)*u)⁻¹)).trans_eq (by field_simp)
  · exact (one_le_inv_mul₀ (by positivity)).mpr (count_power (by omega))
  intro r
  have hpow : u^513 = u*u^512 := pow_succ' u 512
  rw [hpow]
  constructor
  · rw [Nat.mul_assoc u,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ht
  · rw [Nat.mul_assoc u,Nat.cast_mul u,mul_pow]
    exact le_of_eq (by rw [inv_mul_cancel_left₀ (by positivity : (u:ℝ)^(513*380+1:ℕ) ≠ 0)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment
