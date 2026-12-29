module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Ordinary.Radial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A sublinear real-power cutoff leaves disjoint enclosing balls.
Its inverse polynomial tails absorb any fixed power of the distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Filter
open Letter.Packet.Field
open scoped Topology

def cutoff (δ D : ℝ) : ℕ := ⌊D^δ⌋₊

def aperture (D : ℝ) (hD : 0 < D) : Spacing := ⟨D/8,show 0 < D/8 from div_pos hD (by norm_num)⟩

theorem cutoff_ratio {δ D : ℝ} (hδ : 0 ≤ δ) (hD : 1 ≤ D) :
    (Model.ball (cutoff δ D)).val / (D/8) ≤ 32 * D^(δ-1) := by
  have hpos : 0 < D := zero_lt_one.trans_le hD
  have hpow : 1 ≤ D^δ := Real.one_le_rpow hD hδ
  have hcut : (cutoff δ D:ℝ) ≤ D^δ := Nat.floor_le (by positivity)
  rw [Real.rpow_sub_one hpos.ne']
  change 2*((cutoff δ D:ℝ)+1)/(D/8) ≤ 32*(D^δ/D)
  rw [div_div_eq_mul_div,← mul_div_assoc]
  apply (div_le_div_iff_of_pos_right hpos).mpr
  linarith only [hcut,hpow]

theorem cutoff_fits {D : ℕ → ℝ} (hD : ∀ k, 1 ≤ D k)
    (hTop : Tendsto D atTop atTop) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    ∀ᶠ k in atTop, (Model.ball (cutoff δ (D k))).val ≤ D k/8 := by
  have ht : Tendsto (fun k => 32 * D k^(δ-1)) atTop (𝓝 0) := by
    have he : δ-1 = -(1-δ) := by ring
    simpa only [he,mul_zero,Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hδ')).comp hTop).const_mul (32:ℝ)
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ) < 1)] with k hk
  apply (div_le_one (by have := hD k; positivity : 0 < D k/8)).mp
  exact (cutoff_ratio hδ (hD k)).trans hk.le

theorem cutoff_high {D : ℕ → ℝ} (hD : ∀ k, 1 ≤ D k)
    (hTop : Tendsto D atTop atTop) {δ α : ℝ} (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hdecay : 3+(δ-1)*α < 0) :
    Tendsto (fun k => D k^3 * ((Model.ball (cutoff δ (D k))).val/(D k/8))^α)
      atTop (𝓝 0) := by
  let s := 3+(δ-1)*α
  have hs : Tendsto (fun k => (32:ℝ)^α * D k^s) atTop (𝓝 0) := by
    change Tendsto (fun k => (32:ℝ)^α * D k^(3+(δ-1)*α)) atTop (𝓝 0)
    simpa only [neg_neg,mul_zero,Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (neg_pos.mpr hdecay)).comp hTop).const_mul ((32:ℝ)^α)
  have hnon (k : ℕ) : 0 ≤ (Model.ball (cutoff δ (D k))).val / (D k/8) :=
    div_nonneg (Model.ball _).property.le (div_nonneg (zero_le_one.trans (hD k)) (by norm_num))
  refine squeeze_zero
    (fun k => mul_nonneg (pow_nonneg (zero_le_one.trans (hD k)) _) (Real.rpow_nonneg (hnon k) _))
    (fun k => ?_) hs
  have hpos : 0 < D k := zero_lt_one.trans_le (hD k)
  have hb := Real.rpow_le_rpow (hnon k) (cutoff_ratio hδ (hD k)) hα
  refine (mul_le_mul_of_nonneg_left hb (pow_nonneg hpos.le 3)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 32) (by positivity),
    ← Real.rpow_mul hpos.le,mul_left_comm,← Real.rpow_ofNat (D k) 3,← Real.rpow_add hpos]

theorem cutoff_tail {D : ℕ → ℝ} (hD : ∀ k, 1 ≤ D k)
    (hTop : Tendsto D atTop atTop) {δ : ℝ} (hδ : 0 < δ)
    (a : ℕ) {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n)
    (hsmall : ∀ k : ℕ, ∃ C ≥ (0:ℝ), ∀ n : ℕ, F n ≤ C/((n:ℝ)+1)^k) :
    Tendsto (fun n => D n^a * F (cutoff δ (D n))) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((a:ℝ)/δ)
  have hneg : (a:ℝ)-δ*(k:ℝ) < 0 := by
    have := (div_lt_iff₀ hδ).mp hk
    linarith only [this]
  obtain ⟨C,hC,hbound⟩ := hsmall k
  have ht : Tendsto (fun n => C * D n^((a:ℝ)-δ*(k:ℝ))) atTop (𝓝 0) := by
    have he : (a:ℝ)-δ*(k:ℝ) = -(-((a:ℝ)-δ*(k:ℝ))) := by ring
    simpa only [← he,mul_zero,Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (neg_pos.mpr hneg)).comp hTop).const_mul C
  refine squeeze_zero (fun n => mul_nonneg (pow_nonneg ((hD n).trans' zero_le_one) _) (hF _))
    (fun n => ?_) ht
  have hn : 0 < D n := zero_lt_one.trans_le (hD n)
  have hc : (D n^δ)^k ≤ ((cutoff δ (D n):ℝ)+1)^k :=
    pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) (Nat.lt_floor_add_one _).le _
  calc
    _ ≤ D n^a * (C / ((cutoff δ (D n):ℝ)+1)^k) :=
      mul_le_mul_of_nonneg_left (hbound _) (pow_nonneg hn.le _)
    _ ≤ D n^a * (C / (D n^δ)^k) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC
        (pow_pos (Real.rpow_pos_of_pos hn _) _) hc) (pow_nonneg hn.le _)
    _ = _ := by
      rw [Real.rpow_sub hn,Real.rpow_natCast,Real.rpow_mul_natCast hn.le]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
