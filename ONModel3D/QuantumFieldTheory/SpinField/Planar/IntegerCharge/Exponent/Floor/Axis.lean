module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Magnetic.Record
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Auxiliary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common axial lower bound pays for the inverse three-halves power
and for the magnetic density at every radius at least half as large. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor

open NonGaussian Scaling Scaling.Collision QFTInfra.Foundation
open Threshold Budget
open Critical (slidingConstant slidingConstant_pos)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

private theorem twice (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    boxDensity ν R ≤ 8 * boxDensity ν (2 * R) := by
  unfold boxDensity
  refine (div_le_div_of_nonneg_right (boxSum_mono hν (show R ≤ 2 * R by omega))
    (by positivity : 0 ≤ (R : ℝ) ^ 3)).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,← div_div]
  ring

theorem axis (h : Magnetic ν S z μ Δ) :
    ∃ D : ℝ, 0 < D ∧ (∀ j : ℕ, ((2 : ℝ) ^ j) ^ (-(3 / 2 : ℝ)) ≤ D * axial ν (2 ^ j)) ∧
      ∀ j R : ℕ, 2 ^ j ≤ 2 * R → boxDensity ν R ≤ D * axial ν (2 ^ j) := by
  have he : 0 < 3 - 2 * Δ - 3 / 2 := by linarith only [h.small]
  obtain ⟨A,_,ha⟩ := h.mass _ he
  have hb (j i : ℕ) (hi : i ≤ j) :
      dyadicLog (boxSum ν) i - dyadicLog (boxSum ν) j ≤ A - 3 / 2 * ((j : ℝ) - i) := by
    change Growth.History.mass ν i - Growth.History.mass ν j ≤ _
    linarith only [(abs_le.mp (ha i j hi)).1]
  obtain ⟨K,hK,hk⟩ := Qualification.axial_of_decay h.free (p := 3 / 2)
    (by norm_num) (by norm_num) A 1
  have hd (j : ℕ) : boxDensity ν (2 ^ j) ≤ K * axial ν (2 ^ j) := by
    have hh := hk j (hb j)
    rw [one_mul] at hh
    rw [boxDensity,Nat.cast_pow,Nat.cast_two,div_le_iff₀ (by positivity),mul_right_comm]
    exact hh
  let C := (2 : ℝ) ^ (A - dyadicLog (boxSum ν) 0)
  have hC : 0 < C := by unfold C; positivity
  have hs := slidingConstant_pos
  refine ⟨max (C * K) (8 * (slidingConstant * K)),lt_max_of_lt_left (mul_pos hC hK),?_,?_⟩
  · intro j
    have hl : ((2 : ℝ) ^ j) ^ (-(3 / 2 : ℝ)) ≤ C * boxDensity ν (2 ^ j) := by
      apply (Real.logb_le_logb one_lt_two (by positivity)
        (mul_pos hC (boxDensity_pos h.free (by positivity)))).mp
      rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity),logb_two_pow,
        Real.logb_mul hC.ne' (boxDensity_pos h.free (by positivity)).ne',
        Qualification.log_density h.free]
      unfold C
      rw [Real.logb_rpow two_pos (by norm_num)]
      have hl := hb j 0 (Nat.zero_le _)
      rw [Nat.cast_zero,sub_zero] at hl
      linarith only [hl]
    refine (hl.trans (mul_le_mul_of_nonneg_left (hd j) hC.le)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (axial_pos h.free _).le
  · intro j R hj
    have hu := Bridge.Chain.Adaptive.density_far h.free (by positivity) hj
    refine ((twice h.free R).trans (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left (hd j) hs.le)) (by norm_num))).trans ?_
    rw [← mul_assoc slidingConstant,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (axial_pos h.free _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor
