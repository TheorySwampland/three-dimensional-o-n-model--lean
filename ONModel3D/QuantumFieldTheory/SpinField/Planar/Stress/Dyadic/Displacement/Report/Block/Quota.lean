module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Block.Row

/-!
# Omitted cells and block coefficient bounds
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Block

open Matrix MeasureTheory
open Gaussian (Table Frame)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

namespace Partition

def choose (tag : I → J) (R H : ℝ) : Partition I J where
  tag := tag
  keep j := decide (R ≤ H * ((Finset.univ.filter (fun i => tag i = j)).card:ℝ))

variable {R H : ℝ} (tag : I → J)

omit [Fintype J] in
theorem keep_iff (j : J) :
    (choose tag R H).keep j ↔ R ≤ H * ((choose tag R H).cell j).card := by
  simp only [choose,cell,decide_eq_true_eq]
  rfl

omit [Fintype J] in
theorem small_weight (hR : 0 < R) (hH : 0 < H) (j : J) :
    (choose tag R H).weight j ^ 2 * R ≤ H := by
  rw [weight_sq]
  split
  · rename_i h
    have hh := (keep_iff tag j).mp h
    have hn : 0 < (((choose tag R H).cell j).card:ℝ) :=
      pos_of_mul_pos_right (hR.trans_le hh) hH.le
    rw [inv_mul_le_iff₀ hn,mul_comm]
    exact hh
  · rw [zero_mul]
    exact hH.le

omit [Fintype J] in
theorem small_entry (hR : 0 < R) (hH : 0 < H) (i : I) (j : J) :
    (choose tag R H).matrix i j ^ 2 * R ≤ H := by
  simp only [matrix,Matrix.of_apply]
  split
  · exact small_weight tag hR hH j
  · rw [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul]
    exact hH.le

theorem missed (hR : 0 < R) (H : ℝ) :
    H * (choose tag R H).missing.card ≤ Fintype.card J * R := by
  let P := choose tag R H
  let T := Finset.univ.filter (fun j => ¬ P.keep j)
  have he : ∑ j ∈ T, (P.cell j).card = P.missing.card := by
    have h := Finset.sum_card_fiberwise_eq_card_filter Finset.univ T P.tag
    simpa only [cell,T,missing,Finset.mem_filter,Finset.mem_univ,true_and] using h
  have hb (j : J) (hj : j ∈ T) : H * ((P.cell j).card:ℝ) ≤ R := by
    have hh : ¬ P.keep j := (Finset.mem_filter.mp hj).2
    exact (lt_of_not_ge ((keep_iff tag j).not.mp hh)).le
  have hc : (T.card : ℝ) ≤ Fintype.card J :=
    Nat.cast_le.mpr (Finset.card_le_univ _)
  change H * (P.missing.card:ℝ) ≤ _
  rw [← he,Nat.cast_sum,Finset.mul_sum]
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hR.le

end Partition

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Block
end
