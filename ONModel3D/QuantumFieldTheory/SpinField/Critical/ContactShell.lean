module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mesh

/-! A shell in the three-dimensional sup norm has quadratic size.
Summing the inverse-distance covariance weight over a block row
therefore costs at most the square of the number of blocks per side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open StatisticalMechanics.PhaseDiagram

theorem mem_box_norm {x : Site} {r : ℕ} : x ∈ box r ↔ ‖x‖ ≤ (r:ℝ) := by
  rw [Pressure.box_mem_iff,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  apply forall_congr'
  intro i
  rw [Int.norm_eq_abs,abs_le]
  norm_cast

theorem sub_mem_double_box {u v : Site} {r : ℕ} (hu : u ∈ box r) (hv : v ∈ box r) :
    u - v ∈ box (2*r) := by
  rw [mem_box_norm,Nat.cast_mul,Nat.cast_ofNat,two_mul]
  exact (norm_sub_le u v).trans (add_le_add (mem_box_norm.mp hu) (mem_box_norm.mp hv))

def contactWeight (u : Site) : ℝ := (1 + ‖u‖)⁻¹

theorem contactWeight_nonneg (u : Site) : 0 ≤ contactWeight u := by
  unfold contactWeight
  positivity

theorem contactWeight_le_one (u : Site) : contactWeight u ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg _))

theorem contactWeight_shell (r : ℕ) :
    ∑ u ∈ box (r+1) \ box r, contactWeight u ≤ 26 * (r+1:ℝ) := by
  have hcard : ((box (r+1) \ box r).card : ℝ) ≤ 26 * (r+1:ℝ)^2 := by
    rw [Finset.card_sdiff_of_subset (Pressure.box_succ r),
      Nat.cast_sub (Finset.card_le_card (Pressure.box_succ r)),Pressure.box_card,Pressure.box_card]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hle (u) (hu : u ∈ box (r+1) \ box r) : contactWeight u ≤ (1 + (r:ℝ))⁻¹ := by
    have h := lt_of_not_ge (mt mem_box_norm.mpr (Finset.mem_sdiff.mp hu).2)
    exact inv_anti₀ (by positivity) (add_le_add_right h.le _)
  refine (Finset.sum_le_card_nsmul _ _ _ hle).trans ?_
  rw [nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact hcard.trans_eq (by ring)

theorem contactWeight_box (r : ℕ) :
    ∑ u ∈ box r, contactWeight u ≤ 26 * (r+1:ℝ)^2 := by
  induction r with
  | zero =>
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => contactWeight_le_one u).trans ?_
    norm_num [Pressure.box_card]
  | succ r ih =>
    rw [← Finset.sum_sdiff (Pressure.box_succ r)]
    refine (add_le_add (contactWeight_shell r) ih).trans ?_
    push_cast
    nlinarith

theorem contactWeight_row {r : ℕ} {u : Site} (hu : u ∈ box r) :
    ∑ v ∈ box r, contactWeight (u-v) ≤ 26 * (2*r+1:ℝ)^2 := by
  have hinj : Set.InjOn (fun v => u-v) (box r : Set Site) :=
    fun _ _ _ _ h => sub_right_injective h
  rw [← Finset.sum_image (f := contactWeight) hinj]
  have hsub : (box r).image (fun v => u-v) ⊆ box (2*r) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    exact sub_mem_double_box hu hv
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun _ _ _ => contactWeight_nonneg _).trans ?_
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using contactWeight_box (2*r)

theorem contactWeight_sum (r : ℕ) :
    ∑ u ∈ box r, ∑ v ∈ box r, contactWeight (u-v) ≤ 26 * (2*r+1:ℝ)^5 := by
  refine (Finset.sum_le_card_nsmul _ _ _ fun _ hu => contactWeight_row hu).trans_eq ?_
  rw [nsmul_eq_mul,Pressure.box_card]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
