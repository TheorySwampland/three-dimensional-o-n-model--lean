module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Damage

/-! The loss of the legs and marks between bounded weights in a finite set is at most the damage of the ordinary and marked probes of the set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open Bridge
open Chain (mag probe damage)

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {p q r : I → ℝ} {D : Finset I} {F H : ℝ} {f h : I → ℝ}

omit [DecidableEq I] in
theorem mag_gap (p r : I → ℝ) (D : Finset I) : mag g p D - mag g r D =
    ∑ y ∈ D, ∑ b ∈ D, (response g p b y - response g r b y) := by
  simp only [mag,Chain.row,Finset.sum_sub_distrib]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun a b => response g r a b)]

omit [DecidableEq I] in
theorem probe_gap (p r : I → ℝ) (D : Finset I) : probe g p D D - probe g r D D =
    ∑ y ∈ D, ∑ a ∈ D, ∑ b ∈ D, (pairResponse g p a b y / 2 - pairResponse g r a b y / 2) := by
  have h (s : I → ℝ) : probe g s D D = ∑ y ∈ D, ∑ a ∈ D, ∑ b ∈ D, pairResponse g s a b y / 2 := by
    rw [Finset.sum_comm]
    simp only [probe,Trial.markMass]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [h,h]
  simp only [Finset.sum_sub_distrib]

omit [DecidableEq I] in
/-- The loss of one leg from a bounded weight in D. -/
theorem near_gap (hr : r ≤ q) (hq : q ≤ p) (hF : 0 ≤ F) (hf : ∀ b, f b ≤ F)
    (hz : ∀ b, b ∉ D → f b = 0) (y : I) : near g q y f - near g r y f ≤
      F * ∑ b ∈ D, (response g p b y - response g r b y) := by
  rw [near,near,← Finset.sum_sub_distrib,Finset.mul_sum,
    ← Finset.sum_subset (Finset.subset_univ D) fun b _ hb => by
      rw [hz b hb,zero_mul,zero_mul,sub_zero]]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_sub]
  exact mul_le_mul (hf b) (sub_le_sub_right (response_mono _ hq b y) _)
    (sub_nonneg.mpr (response_mono _ hr b y)) hF

omit [DecidableEq I] in
/-- The loss of one mark between bounded weights in D. -/
theorem cross_gap (h₀ : 0 ≤ r) (hr : r ≤ q) (hq : q ≤ p) (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hf : ∀ b, f b ≤ F) (hh : ∀ b, h b ≤ H) (hh₀ : ∀ b, 0 ≤ h b) (hz : ∀ b, b ∉ D → f b = 0)
    (hz' : ∀ b, b ∉ D → h b = 0) (y : I) : cross g q y f h - cross g r y f h ≤
      F * H * ∑ a ∈ D, ∑ b ∈ D, (pairResponse g p a b y / 2 - pairResponse g r a b y / 2) := by
  have he (s : I → ℝ) : cross g s y f h =
      ∑ a ∈ D, ∑ b ∈ D, f a * h b * (pairResponse g s a b y / 2) := by
    rw [cross,Finset.sum_div,← Finset.sum_subset (Finset.subset_univ D) fun a _ ha => by
      simp only [hz a ha,zero_mul,Finset.sum_const_zero,zero_div]]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div,← Finset.sum_subset (Finset.subset_univ D) fun b _ hb => by
      simp only [hz' b hb,mul_zero,zero_mul,zero_div]]
    exact Finset.sum_congr rfl fun b _ => mul_div_assoc ..
  rw [he,he,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_sub]
  exact mul_le_mul (mul_le_mul (hf a) (hh b) (hh₀ b) hF)
    (sub_le_sub_right (div_le_div_of_nonneg_right (pairResponse_mono _ (h₀.trans hr) hq a b y)
      zero_le_two) _)
    (sub_nonneg.mpr (div_le_div_of_nonneg_right (pairResponse_mono _ h₀ hr a b y) zero_le_two))
    (mul_nonneg hF hH)

omit [DecidableEq I] in
/-- Both losses together, summed over the marked sites. -/
theorem gap_damage (h₀ : 0 ≤ r) (hr : r ≤ q) (hq : q ≤ 1) (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hf : ∀ b, f b ≤ F) (hh : ∀ b, h b ≤ H) (hh₀ : ∀ b, 0 ≤ h b)
    (hz : ∀ b, b ∉ D → f b = 0) (hz' : ∀ b, b ∉ D → h b = 0) {T : Finset I} (hT : T ⊆ D)
    {m C t : ℝ} (hm : 0 < m) (ht : 0 < t) (hC : 0 ≤ C) (hmt : m ≤ C * t) :
    ∑ y ∈ T, ((near g q y f - near g r y f) + (cross g q y f h - cross g r y f h) / t) ≤
      (F + F*H*C) * damage g D D m r := by
  have hr₁ := hr.trans hq
  have g₁ : 0 ≤ mag g 1 D - mag g r D := by
    rw [mag_gap]
    exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun b _ =>
      sub_nonneg.mpr (response_mono _ hr₁ b y)
  have g₂ : 0 ≤ probe g 1 D D - probe g r D D := by
    rw [probe_gap]
    exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      sub_nonneg.mpr (div_le_div_of_nonneg_right (pairResponse_mono _ h₀ hr₁ a b y) zero_le_two)
  have h₁ : ∑ y ∈ T, (near g q y f - near g r y f) ≤ F * (mag g 1 D - mag g r D) := by
    rw [mag_gap,Finset.mul_sum]
    refine (Finset.sum_le_sum fun y _ => near_gap g hr hq hF hf hz y).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hT fun y _ _ => mul_nonneg hF
        (Finset.sum_nonneg fun b _ => sub_nonneg.mpr (response_mono _ hr₁ b y)))
  have h₂ : ∑ y ∈ T, (cross g q y f h - cross g r y f h) / t ≤
      F*H*(probe g 1 D D - probe g r D D) / t := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ ht.le
    rw [probe_gap,Finset.mul_sum]
    refine (Finset.sum_le_sum fun y _ => cross_gap g h₀ hr hq hF hH hf hh hh₀ hz hz' y).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hT fun y _ _ => mul_nonneg (mul_nonneg hF hH)
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sub_nonneg.mpr
          (div_le_div_of_nonneg_right (pairResponse_mono _ h₀ hr₁ a b y) zero_le_two)))
  have h₃ : F*H*(probe g 1 D D - probe g r D D) / t ≤
      F*H*C*((probe g 1 D D - probe g r D D) / m) := by
    rw [mul_div_assoc',div_le_div_iff₀ ht hm]
    have := mul_le_mul_of_nonneg_left hmt (mul_nonneg (mul_nonneg hF hH) g₂)
    linarith only [this]
  rw [Finset.sum_add_distrib,damage]
  have k₁ := mul_nonneg (mul_nonneg (mul_nonneg hF hH) hC) g₁
  have k₂ := mul_nonneg hF (div_nonneg g₂ hm.le)
  linarith only [h₁,h₂,h₃,k₁,k₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
