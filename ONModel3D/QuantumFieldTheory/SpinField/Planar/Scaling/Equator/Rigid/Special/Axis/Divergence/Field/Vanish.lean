module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Net
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! With a poly-logarithmic cutoff the hull weight is smaller than the gain
of the smearing at a radius equal to the square root of the width, and
the distance from the hull vanishes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical Filter MeasureTheory
open Slice
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open Stress.Fixed.Construction.Response.Coarse (absorb)
open scoped Topology

variable {W : Grid.Window} {k : ℕ} {A : ℝ}

/-- A power of the cutoff is absorbed by any power of the width. -/
private theorem cutoff (A : ℝ) (q : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), depth A h^q ≤ h^(-s) := by
  filter_upwards [absorb hs A q,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
    with h h₁ hp hp'
  have hp₀ : 0 < h := hp
  rw [Real.rpow_natCast] at h₁
  rw [Real.rpow_neg hp₀.le,← one_div,le_div_iff₀ (Real.rpow_pos_of_pos hp₀ s),mul_comm]
  exact h₁.trans (Real.rpow_le_one hp₀.le (le_of_lt hp') (by positivity))

variable {ι : Type*} {l : Filter ι} {ε : ι → Spacing}

private theorem inverse_large {h : ℝ} (h₀ : 0 < h) (h₁ : h < 1) : 1 ≤ h⁻¹ := (one_le_inv₀ h₀).mpr h₁.le

theorem excess_vanish (hk : 1 ≤ (k:ℝ)) (hA : 0 ≤ A) (hε : Tendsto (fun i => (ε i).val) l (𝓝[>] 0)) :
    Tendsto (fun i => excess W k (depth A (ε i).val) (ε i).val⁻¹ (ε i)) l (𝓝 0) := by
  let c := Grid.Net.capacity k
  have hc : 0 < c := Grid.Net.capacity_pos k
  obtain ⟨C,hC⟩ : ∃ C : ℝ, C = ((k:ℝ)^3 * (2*6^3*360*(5^6 *
    Posterior.mixedCost (Signal.rate (cap W k)) (max 2 (cap W k)) *
    (1+√(Posterior.momentCost (Signal.rate (cap W k)) (max 2 (cap W k)) 24)+Grid.noiseMoment)))) := ⟨_,rfl⟩
  have hlim : Tendsto (fun i => |C| * (c^11 * ((ε i).val)^2)) l (𝓝 0) := by
    have h := (((hε.mono_right nhdsWithin_le_nhds).pow 2).const_mul (c^11)).const_mul |C|
    simpa using h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hε.eventually (cutoff A 33 one_pos),hε.eventually self_mem_nhdsWithin,
    hε.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)),
    hε.eventually (Stress.Fixed.Construction.Response.Coarse.depth_large hA)] with i h₁ h₂ h₃ h₄
  have hp : 0 < (ε i).val := h₂
  obtain ⟨h₅,h₆⟩ := excess_le (W := W) hk h₄ (inverse_large hp h₃) (ε i) rfl
  rw [Real.norm_of_nonneg h₅]
  refine h₆.trans ?_
  rw [← hC]
  refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  rw [mul_pow,← pow_mul,inv_inv,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.rpow_neg hp.le,Real.rpow_one] at h₁
  calc
    _ ≤ (ε i).val⁻¹ * (ε i).val^3 := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by field_simp

/-- The weight loses against the gain at the radius √ε. -/
theorem weight_vanish (hk : 1 ≤ (k:ℝ)) (hA : 0 ≤ A) (hε : Tendsto (fun i => (ε i).val) l (𝓝[>] 0)) :
    Tendsto (fun i => weight W k (depth A (ε i).val) (ε i).val⁻¹ (ε i) *
      Real.exp (-((√(ε i).val)^(-(1/3:ℝ))))) l (𝓝 0) := by
  let c := Grid.Net.capacity k
  have hc : 0 < c := Grid.Net.capacity_pos k
  obtain ⟨C,hC⟩ : ∃ C : ℝ, C = ((k:ℝ)^3 * (2*6^3*360*(8*Posterior.mixedCost (Signal.rate (cap W k)) (max 2 (cap W k))) +
    2*6^3*360*cost (Signal.rate (cap W k)) (max 2 (cap W k)))) := ⟨_,rfl⟩
  have hZ : Tendsto (fun i => (ε i).val^(-(1/12:ℝ))) l atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).comp hε
  have hlim : Tendsto (fun i => |C| * c^8 * (((ε i).val^(-(1/12:ℝ)))^120 * Real.exp (-(ε i).val^(-(1/12:ℝ))))) l (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 120).comp hZ).const_mul (|C| * c^8)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hε.eventually (cutoff A 24 one_pos),hε.eventually (cutoff A 3 (by norm_num : (0:ℝ) < 1/24)),
    hε.eventually (cutoff 1 1 (by norm_num : (0:ℝ) < 1/24)),hε.eventually self_mem_nhdsWithin,
    hε.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)),
    hε.eventually (Stress.Fixed.Construction.Response.Coarse.depth_large hA),hZ.eventually_ge_atTop (c+1)]
    with i h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hp : 0 < (ε i).val := h₄
  let h := (ε i).val
  let Z := h^(-(1/12:ℝ))
  have hY := inverse_large hp h₅
  have hZ₀ : 0 < Z := Real.rpow_pos_of_pos hp _
  have hb := weight_le (W := W) hk h₆ hY (ε i) rfl
  have hY₁₀ : h⁻¹^10 = Z^120 := by
    rw [← Real.rpow_natCast Z,← Real.rpow_mul hp.le,inv_pow,← Real.rpow_natCast h,← Real.rpow_neg hp.le]
    norm_num
  have hroot : (√h)^(-(1/3:ℝ)) = Z^2 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_natCast Z,← Real.rpow_mul hp.le]
    norm_num
  have hlog : Real.log (2*h⁻¹) ≤ depth 1 h := by
    rw [depth,Real.rpow_one,Real.log_mul two_ne_zero (inv_ne_zero hp.ne'),one_div]
    linarith only [Real.log_two_lt_d9]
  have hexp : c * depth A h^3 * Real.log (2*h⁻¹) ≤ c * Z := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have hl₀ : 0 ≤ Real.log (2*h⁻¹) := Real.log_nonneg (by linarith only [hY])
    rw [pow_one] at h₃
    calc
      _ ≤ h^(-(1/24:ℝ)) * h^(-(1/24:ℝ)) :=
        mul_le_mul h₂ (hlog.trans h₃) hl₀ (Real.rpow_nonneg hp.le _)
      _ = Z := by rw [← Real.rpow_add hp]; congr 1; norm_num
  have hP : (c * depth A h^3)^8 ≤ c^8 * h⁻¹ := by
    rw [mul_pow,← pow_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rwa [Real.rpow_neg hp.le,Real.rpow_one] at h₁
  have hd₀ : 0 ≤ (c * depth A h^3)^8 := by
    have : 0 ≤ depth A h := zero_le_one.trans h₆
    positivity
  have hmain : weight W k (depth A h) h⁻¹ (ε i) ≤ |C| * (c^8 * Z^120 * Real.exp (c*Z)) := by
    refine hb.trans ?_
    rw [← hC]
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    calc
      _ ≤ h⁻¹^9 * (c^8 * h⁻¹) * Real.exp (c*Z) := by gcongr
      _ = _ := by rw [← hY₁₀]; ring
  have hw₀ : 0 ≤ weight W k (depth A h) h⁻¹ (ε i) := weight_nonneg h₆ hY (ε i)
  rw [Real.norm_of_nonneg (by positivity)]
  change weight W k (depth A h) h⁻¹ (ε i) * Real.exp (-((√h)^(-(1/3:ℝ)))) ≤ |C| * c^8 * (Z^120 * Real.exp (-Z))
  rw [hroot]
  refine (mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le).trans ?_
  have he : Real.exp (c*Z) * Real.exp (-Z^2) ≤ Real.exp (-Z) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right (show c+1 ≤ Z from h₇) hZ₀.le]
  calc
    _ = |C| * c^8 * (Z^120 * (Real.exp (c*Z) * Real.exp (-Z^2))) := by ring
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
