module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Average.Square
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Ring

/-! A covariance depending on the difference of two tangent sites
contributes once in the limit of area-normalized square sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Finset

open Filter
open scoped Topology

namespace Average

theorem fraction_le {M : ℕ} (hM : 0 < M) (z : Tangent) : fraction M z ≤ 1 := by
  have hc := (card_le_card (filter_subset (fun x => x-z ∈ square M) (square M))).trans_eq
    (card_square M)
  rw [fraction,inv_mul_le_iff₀ (by positivity),mul_one]
  exact_mod_cast hc

private theorem side (a : ℤ) :
    Tendsto (fun M : ℕ => (M:ℝ)⁻¹ * (((M:ℤ)-|a|).toNat : ℝ)) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (|(a:ℝ)|))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  rw [sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop |a|.toNat] with M hM
  have hn : 0 < (M:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hM
  have ha : 0 ≤ (M:ℤ)-|a| := by omega
  rw [← Int.cast_natCast ((M:ℤ)-|a|).toNat,Int.toNat_of_nonneg ha,Int.cast_sub,Int.cast_natCast,Int.cast_abs,
    mul_sub,inv_mul_cancel₀ hn.ne',div_eq_inv_mul]

theorem fraction_limit (z : Tangent) :
    Tendsto (fun M => fraction M z) atTop (𝓝 1) := by
  have h := (side (z 0)).mul (side (z 1))
  rw [one_mul] at h
  refine h.congr fun M => ?_
  rw [fraction,card_common,Fin.prod_univ_two,Nat.cast_mul,← inv_pow]
  ring

private theorem row (M : ℕ) (c : Tangent → ℝ) (x : Tangent) :
    HasSum (fun z => if x-z ∈ square M then c z else 0) (∑ y ∈ square M, c (x-y)) := by
  let E : Tangent ≃ Tangent := ⟨fun y => x-y,fun y => x-y,sub_sub_cancel x,sub_sub_cancel x⟩
  refine E.hasSum_iff.mp ?_
  simp only [Function.comp_def,show ∀ y, E y = x-y from fun _ => rfl,sub_sub_cancel]
  have he : (∑ y ∈ square M, if y ∈ square M then c (x-y) else 0) =
      ∑ y ∈ square M, c (x-y) := sum_congr rfl fun _ hy => ite_eq_left hy
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero fun y hy => ite_eq_right hy

theorem expand (M : ℕ) (c : Tangent → ℝ) :
    HasSum (fun z => fraction M z * c z) (length M c) := by
  have ht := hasSum_sum (s := square M) fun x _ => row M c x
  have he (z : Tangent) : (∑ x ∈ square M, if x-z ∈ square M then c z else 0) =
      ((common M z).card:ℝ) * c z := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  simpa only [length,fraction,he,mul_assoc] using ht.mul_left (((M:ℝ)^2)⁻¹)

end Average

theorem average {c : Tangent → ℝ} (hc : Summable c) :
    Tendsto (fun M => length M c) atTop (𝓝 (∑' i, c i)) := by
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun M z => Average.fraction M z * c z) (g := c) hc.abs
    (fun z => by simpa using (Average.fraction_limit z).mul_const (c z))
    (by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with M hM z
      rw [norm_mul,Real.norm_eq_abs (c z),Real.norm_of_nonneg (show 0 ≤ Average.fraction M z by
        unfold Average.fraction; positivity)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Average.fraction_le hM z))
  exact ht.congr fun M => (Average.expand M c).tsum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
