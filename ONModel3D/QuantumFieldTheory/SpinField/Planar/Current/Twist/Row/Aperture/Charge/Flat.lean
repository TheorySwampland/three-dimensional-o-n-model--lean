module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Row

/-! On a flat sequence the amplitude at the outer scale is small
compared with its value at a contracted scale. This makes the
single-center hit bound small for every fixed endpoint margin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover

open Filter NonGaussian Qualification
open IntegerCharge.Growth.History (State)
open Scaling.Record.Axis (volumeWeight)
open Scaling.Record.Contact (unit TimeBound Flat weight_eq)
open Scaling.Thermal.Length (ends)
open scoped ENNReal

variable {ν : State} {p A K H ε : ℝ} {B k j : ℕ} {u : ℕ → ℕ}

theorem amplitude_drop (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H) (hk : k ≤ j)
    (hw : volumeWeight ν j ≤ H * volumeWeight ν (j-k)) :
    (2:ℝ)^k * amplitude ν (2^j) ≤ Real.sqrt H * amplitude ν (2^(j-k)) := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (amplitude_pos hν _).le)
  rw [mul_pow,mul_pow,Real.sq_sqrt hH.le]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (one_le_pow₀ one_le_two : (1:ℝ) ≤ 2^k) (show 2 ≤ 3 by decide)) (sq_nonneg _)).trans ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2:ℝ)^(j-k))^3)
  rw [← mul_assoc,← mul_pow,← pow_add,Nat.sub_add_cancel hk,
    mul_left_comm _ H,← weight_eq hν,← weight_eq hν]
  exact hw

theorem flat_hit (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hB : 10 ≤ B) (hK : 0 < K) (ht : TimeBound ν B K)
    (a A' : ℝ) (ha : 0 < a) (hH : 0 < H) (hf : Flat ν u H) (hu : Tendsto u atTop atTop)
    (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop, ∀ z : Site,
      ENNReal.ofReal (unit ν (u n)) * (∑ e ∈ ends a A' (u n) z, hit N (u n-k) z e) ≤
        ENNReal.ofReal ε := by
  obtain ⟨C,hC,L,hr⟩ := hit_bound hν hp hA hg hB hK ht a A' ha
  have htend := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [eventually_ge_atTop L,htend.eventually_ge_atTop (C * Real.sqrt H / ε)]
    with k hk hk'
  filter_upwards [hu.eventually (eventually_ge_atTop k),hf k] with n hn hw
  have hd := amplitude_drop hν hH hn hw
  have hb := (div_le_iff₀ he).mp hk'
  have hm : C * amplitude ν (2^(u n)) ≤ ε * amplitude ν (2^(u n-k)) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^k)
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hd hC.le).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (amplitude_pos hν _).le
  filter_upwards [hr (u n-k) (u n) (by omega)] with N hN z
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr
    (amplitude_pos hν (2^(u n-k)))).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul he.le]
  exact (hN z).trans (ENNReal.ofReal_le_ofReal hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover
