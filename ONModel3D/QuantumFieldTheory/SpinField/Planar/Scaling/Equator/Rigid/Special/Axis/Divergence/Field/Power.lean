module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Rate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Vanish
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The hull weight loses against the gain of the smearing at every radius which
is a positive power of the width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical Filter MeasureTheory
open Slice
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open scoped Topology

variable {W : Grid.Window} {k : ℕ} {A κ : ℝ} {ι : Type*} {l : Filter ι} {ε : ι → Spacing}

theorem weight_power (hk : 1 ≤ (k:ℝ)) (hA : 0 ≤ A) (hκ : 0 < κ)
    (hε : Tendsto (fun i => (ε i).val) l (𝓝[>] 0)) :
    Tendsto (fun i => weight W k (depth A (ε i).val) (ε i).val⁻¹ (ε i) *
      Real.exp (-(((ε i).val^κ)^(-(1/3:ℝ))))) l (𝓝 0) := by
  let c := Grid.Net.capacity k
  have hc : 0 < c := Grid.Net.capacity_pos k
  obtain ⟨C,hC⟩ : ∃ C : ℝ, C = ((k:ℝ)^3 * (2*6^3*360*(8*Posterior.mixedCost (Signal.rate (cap W k)) (max 2 (cap W k))) +
    2*6^3*360*cost (Signal.rate (cap W k)) (max 2 (cap W k)))) := ⟨_,rfl⟩
  have hκ₆ : -(κ/6) < 0 := by linarith only [hκ]
  have hκ₁₂ : 0 < κ/12 := by linarith only [hκ]
  have hZ : Tendsto (fun i => (ε i).val^(-(κ/6))) l atTop :=
    (tendsto_rpow_neg_nhdsGT_zero hκ₆).comp hε
  have hlim : Tendsto (fun i => |C| * c^8 * (((ε i).val^(-(κ/6)))^(60/κ) * Real.exp (-(1:ℝ) * (ε i).val^(-(κ/6))))) l (𝓝 0) := by
    simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (60/κ) 1 one_pos).comp hZ).const_mul (|C| * c^8)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hε.eventually (cutoff A 24 one_pos),hε.eventually (cutoff A 3 hκ₁₂),
    hε.eventually (cutoff 1 1 hκ₁₂),hε.eventually self_mem_nhdsWithin,
    hε.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)),
    hε.eventually (Stress.Fixed.Construction.Response.Coarse.depth_large hA),hZ.eventually_ge_atTop (c+1)]
    with i h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hp : 0 < (ε i).val := h₄
  let h := (ε i).val
  let Z := h^(-(κ/6))
  have hY := inverse_large hp h₅
  have hZ₀ : 0 < Z := Real.rpow_pos_of_pos hp _
  have hb := weight_le (W := W) hk h₆ hY (ε i) rfl
  have hY₁₀ : h⁻¹^10 = Z^(60/κ) := by
    rw [← Real.rpow_mul hp.le,inv_pow,← Real.rpow_natCast h,← Real.rpow_neg hp.le]
    congr 1
    push_cast
    field_simp
    norm_num
  have hroot : (h^κ)^(-(1/3:ℝ)) = Z^2 := by
    rw [← Real.rpow_mul hp.le,← Real.rpow_natCast Z,← Real.rpow_mul hp.le]
    congr 1
    push_cast
    ring
  have hlog : Real.log (2*h⁻¹) ≤ depth 1 h := by
    rw [depth,Real.rpow_one,Real.log_mul two_ne_zero (inv_ne_zero hp.ne'),one_div]
    linarith only [Real.log_two_lt_d9]
  have hexp : c * depth A h^3 * Real.log (2*h⁻¹) ≤ c * Z := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have hl₀ : 0 ≤ Real.log (2*h⁻¹) := Real.log_nonneg (by linarith only [hY])
    rw [pow_one] at h₃
    calc
      _ ≤ h^(-(κ/12)) * h^(-(κ/12)) :=
        mul_le_mul h₂ (hlog.trans h₃) hl₀ (Real.rpow_nonneg hp.le _)
      _ = Z := by rw [← Real.rpow_add hp]; congr 1; ring
  have hP : (c * depth A h^3)^8 ≤ c^8 * h⁻¹ := by
    rw [mul_pow,← pow_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rwa [Real.rpow_neg hp.le,Real.rpow_one] at h₁
  have hd₀ : 0 ≤ (c * depth A h^3)^8 := by
    have : 0 ≤ depth A h := zero_le_one.trans h₆
    positivity
  have hmain : weight W k (depth A h) h⁻¹ (ε i) ≤ |C| * (c^8 * Z^(60/κ) * Real.exp (c*Z)) := by
    refine hb.trans ?_
    rw [← hC]
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    calc
      _ ≤ h⁻¹^9 * (c^8 * h⁻¹) * Real.exp (c*Z) := by gcongr
      _ = _ := by rw [← hY₁₀]; ring
  have hw₀ : 0 ≤ weight W k (depth A h) h⁻¹ (ε i) := weight_nonneg h₆ hY (ε i)
  rw [Real.norm_of_nonneg (by positivity)]
  change weight W k (depth A h) h⁻¹ (ε i) * Real.exp (-((h^κ)^(-(1/3:ℝ)))) ≤ |C| * c^8 * (Z^(60/κ) * Real.exp (-(1:ℝ)*Z))
  rw [hroot,neg_one_mul]
  refine (mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le).trans ?_
  have he : Real.exp (c*Z) * Real.exp (-Z^2) ≤ Real.exp (-Z) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right (show c+1 ≤ Z from h₇) hZ₀.le]
  have hs : 0 ≤ Z^(60/κ) := Real.rpow_nonneg hZ₀.le _
  calc
    _ = |C| * c^8 * (Z^(60/κ) * (Real.exp (c*Z) * Real.exp (-Z^2))) := by ring
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
