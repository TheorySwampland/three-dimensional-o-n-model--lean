module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Clip.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Residual.Combine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! Normalizing adds a bounded multiple of the original prepared
state to the scaled difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clip

open Filter MeasureTheory Real
open Fan (height budget capCost height_pos mass_pos height_gt)

variable {σ e k t : ℝ}

open Noise (cost_pos)
open Fan (capCost_pos)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y u v : H} {B : H →L[ℂ] H}

open Read.Mix (direction norm_direction)

theorem Pair.normalized {J : ℝ} (a : Pair M Ω x y σ e) (hσ : 0 < σ) (he : 0 < e)
    (he' : e ≤ 1/32) (hc : Noise.cost σ*e ≤ 1/2) (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖)
    (hJ : 0 ≤ J) (hp : Prepares M Ω (direction x) J) :
    ‖direction x - direction y‖ ≤ e ∧
    Prepares M Ω (((e⁻¹:ℝ):ℂ) • (direction x - direction y)) (64*(J+expense σ+1)) := by
  let z := ((e⁻¹:ℝ):ℂ) • (x-y)
  let b := ‖y‖⁻¹
  let c := e⁻¹*(‖y‖-‖x‖)*b
  have h₁ := zero_lt_one.trans_le hx
  have h₂ := zero_lt_one.trans_le hy
  have hb : ‖(b:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr h₂).le]
    exact inv_le_one_of_one_le₀ hy
  have ht : e⁻¹*‖x-y‖ ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left a.near (inv_pos.mpr he).le).trans (le_trans ?_ hc)
    exact le_of_eq (by field_simp)
  have hz : ‖z‖ ≤ 1/2 := by
    unfold z
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr he).le]
    exact ht
  have hq : ‖(c:ℂ)‖ ≤ 1/2 := by
    unfold c
    rw [Complex.ofReal_mul,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hb).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr he),abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (inv_pos.mpr he).le).trans ht
  have hf : ((e⁻¹:ℝ):ℂ) • (direction x - direction y) = (c:ℂ) • direction x + (b:ℂ) • z := by
    have hh : (c:ℂ)*(‖x‖:ℂ)⁻¹ = ((e⁻¹:ℝ):ℂ) * ((‖x‖:ℂ)⁻¹ - (b:ℂ)) := by
      have hr : (‖x‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁.ne'
      have hs : (‖y‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₂.ne'
      unfold c b
      simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sub]
      field_simp
    simp only [direction,z,smul_smul,hh]
    unfold b
    rw [Complex.ofReal_inv ‖y‖]
    module
  have hn : ‖((e⁻¹:ℝ):ℂ) • (direction x - direction y)‖ ≤ 1 := by
    rw [hf]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,norm_direction (norm_pos_iff.mp h₁),mul_one]
    linarith only [hq,hz,mul_le_of_le_one_left (norm_nonneg z) hb]
  refine ⟨?_,Residual.combination hp (a.prepares hσ he he') hJ (expense_nonneg hσ)
    (hq.trans (by norm_num)) (hb.trans (by norm_num)) hf hn⟩
  rwa [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr he).le,
    inv_mul_le_iff₀ he,mul_one] at hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clip
