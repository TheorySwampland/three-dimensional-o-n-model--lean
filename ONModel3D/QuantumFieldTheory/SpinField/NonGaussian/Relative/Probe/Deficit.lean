module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Deficit

/-! The same vanishing fourth cumulant controls a sum over two possibly different endpoint sets. The mark is fixed by translation before estimating the total error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe

open Filter MeasureTheory Threshold Bridge Qualification Long.Outward
open Critical (Spacing slidingConstant slidingConstant_pos)
open NearLeg (width width_pos factor factor_pos)
open StatisticalMechanics (free_unique)
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {i R L : ℕ} {x y w : Site} {δ d κ ρ C : ℝ} {E S T U V : Finset Site}
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

theorem nonneg (hν : IsFreeBoundaryState betaChi ν) (o z x y : Site) :
    0 ≤ Bridge.deficit ν o z x y := by
  rw [free_unique hν free_at_chi]
  exact deficit_nonneg betaChi_pos.le o z x y

def loss (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (x y : Site) :=
  ∑ z ∈ box R, Bridge.deficit ν 0 z x y

theorem loss_nonneg (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (x y : Site) :
    0 ≤ loss ν R x y := Finset.sum_nonneg fun _ _ => nonneg hν ..

theorem loss_all (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsNormalized ν F) (hW : VanishingFourth ν F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∑ x ∈ box R, ∑ y ∈ box R, loss ν R x y ≤
      ε * (R:ℝ)^3 * boxSum ν R ^ 2 := by
  filter_upwards [(Charge.boxDeficit_three hν hF hW).eventually (gt_mem_nhds hε),
    eventually_gt_atTop 0] with n h hn
  have hx := boxSum_pos hν n
  have hsub : box n ⊆ box (2*n) := fun z hz => Critical.mem_box_norm.mpr
    ((Critical.mem_box_norm.mp hz).trans (Nat.cast_le.mpr (by omega)))
  have ht := Average.translated_sum_le (nonneg hν) (Average.deficit_shift hν) hsub hsub
  have hl := (div_lt_iff₀ (by positivity : 0 < ((n:ℝ)^3 * boxSum ν n)^2)).mp h
  have hc : (n:ℝ)^3 ≤ (box n).card := by
    rw [box_card]
    exact_mod_cast Nat.pow_le_pow_left (show n ≤ 2*n+1 by omega) 3
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by positivity) hc)
  refine (ht.trans hl.le).trans ?_
  rw [show ε * ((n:ℝ)^3 * boxSum ν n)^2 =
    (n:ℝ)^3 * (ε * n^3 * boxSum ν n ^ 2) by ring]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem loss_small (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsNormalized ν F) (hW : VanishingFourth ν F) (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ U V : Finset Site, U ⊆ box (8*R) → V ⊆ box (8*R) →
      ∑ x ∈ U, ∑ y ∈ V, loss ν (L*R) x y ≤ ε * (R:ℝ)^3 * boxSum ν R ^ 2 := by
  let J := L+8
  have hj : 0 < J := by unfold J; omega
  have hs := slidingConstant_pos
  let e := ε / ((J:ℝ)^3 * (slidingConstant * (J:ℝ)^2)^2)
  have hep : 0 < e := by unfold e; positivity
  have ht : Tendsto (fun n : ℕ => J*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hj) tendsto_id
  filter_upwards [ht.eventually (loss_all hν hF hW hep),eventually_gt_atTop 0] with R hh hr
  intro A B ha hb
  have sub (i : ℕ) (hi : i ≤ J) : box (i*R) ⊆ box (J*R) := fun z hz =>
    Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp hz).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_right R hi)))
  have hsb := sub 8 (by unfold J; omega)
  have he : (∑ x ∈ A, ∑ y ∈ B, loss ν (L*R) x y) ≤
      ∑ x ∈ box (J*R), ∑ y ∈ box (J*R), loss ν (J*R) x y := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (ha.trans hsb)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => loss_nonneg hν ..)
    refine Finset.sum_le_sum fun x _ => le_trans ?_
      (Finset.sum_le_sum_of_subset_of_nonneg (hb.trans hsb) fun _ _ _ => loss_nonneg hν ..)
    refine Finset.sum_le_sum fun y _ => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (sub L (by unfold J; omega)) fun _ _ _ => nonneg hν ..
  refine he.trans (hh.trans ?_)
  have hx := boxSum_pos hν R
  have hz := boxSum_pos hν (J*R)
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le (NearLeg.box_multiple hν hr hj) 2)
    (by positivity : 0 ≤ e * ((J:ℝ)*R)^3)).trans_eq ?_
  unfold e
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe
end
