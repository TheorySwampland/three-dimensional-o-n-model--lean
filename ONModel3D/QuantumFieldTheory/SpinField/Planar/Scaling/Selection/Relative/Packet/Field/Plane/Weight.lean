module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Weight.Difference
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reindex the finite plane energy by the normal displacement.
Zero total covariance cancels the constant overlap. The loss is
controlled by the absolute second moment of the covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Finset

namespace Weight

private theorem row {L : ℕ} (h : 0 < L) (m : ℤ) (c : ℤ → ℝ) :
    HasSum (fun j => weight L m * weight L (m-j) * c j)
      (∑ n ∈ support L, weight L m * weight L n * c (m-n)) := by
  let E : ℤ ≃ ℤ := ⟨fun n => m-n,fun n => m-n,sub_sub_cancel m,sub_sub_cancel m⟩
  refine E.hasSum_iff.mp ?_
  simp only [Function.comp_def,show ∀ n, E n = m-n from fun _ => rfl,sub_sub_cancel]
  exact hasSum_sum_of_ne_finset_zero (fun n hn => by
    rw [weight_outside h hn,mul_zero,zero_mul])

theorem expand {c : ℤ → ℝ} (hc : HasSum c 0) {L : ℕ} (h : 0 < L) :
    HasSum (fun j => (overlap L j - overlap L 0) * c j)
      (∑ m ∈ support L, ∑ n ∈ support L, weight L m * weight L n * c (m-n)) := by
  have ht := hasSum_sum (s := support L) fun m _ => row h m c
  have he := ht.sub (hc.mul_left (overlap L 0))
  simpa only [overlap,sub_mul,sum_mul,mul_zero,sub_zero] using he

private theorem pointwise {L : ℕ} (h : 0 < L) (j : ℤ) (a : ℝ) :
    (overlap L j - overlap L 0) * a ≤ (2 / (L:ℝ)) * ((j:ℝ)^2 * |a|) := by
  let T := (support L).image (fun m => m-j)
  have hs : (∑ m ∈ support L, weight L (m-j)^2) ≤ ∑ m ∈ support L, weight L m ^ 2 := by
    rw [← sum_image (f := fun m => weight L m ^ 2)
      (fun _ _ _ _ he => sub_left_inj.mp he : Set.InjOn (fun m : ℤ => m-j) ↑(support L))]
    refine (sum_subset (s₁ := T ∩ support L) inter_subset_left ?_).symm.trans_le
      (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _))
    intro m hm hn
    rw [weight_outside h (fun ha => hn (mem_inter.mpr ⟨hm,ha⟩)),zero_pow (by decide : 2 ≠ 0)]
  have hx : 0 ≤ overlap L 0 - overlap L j := by
    have hn := sum_nonneg (s := support L) fun m _ => sq_nonneg (weight L m - weight L (m-j))
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum] at hn
    simp only [overlap,sub_zero,← sq]
    linarith only [hn,hs]
  calc
    _ = (overlap L 0 - overlap L j) * (-a) := by ring
    _ ≤ (overlap L 0 - overlap L j) * |a| :=
      mul_le_mul_of_nonneg_left (neg_le_abs _) hx
    _ ≤ (2 * (j:ℝ)^2 / L) * |a| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have he := overlap_bound h j
      rw [show 4 * (j:ℝ)^2 / L = 2 * (2 * (j:ℝ)^2 / L) by ring] at he
      exact le_of_mul_le_mul_left he zero_lt_two
    _ = _ := by ring

end Weight

theorem energy {c : ℤ → ℝ} (hc : HasSum c 0)
    (hs : Summable (fun j : ℤ => (j:ℝ)^2 * |c j|)) :
    ∃ C ≥ (0:ℝ), ∀ L : ℕ, 0 < L →
      (∑ m ∈ support L, ∑ n ∈ support L, weight L m * weight L n * c (m-n)) ≤ C / (L:ℝ) := by
  refine ⟨2 * ∑' j : ℤ, (j:ℝ)^2 * |c j|,
    mul_nonneg zero_le_two (tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)),?_⟩
  intro L h
  exact (hasSum_le (fun j => Weight.pointwise h j (c j)) (Weight.expand hc h)
    (hs.hasSum.mul_left (2 / (L:ℝ)))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
