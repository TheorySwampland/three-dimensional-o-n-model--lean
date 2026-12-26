module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Initial
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Curve

/-! Control the planar excess along the fixed-product curve without
differentiating the field choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure

open Set LeeYang PhaseDiagram Moderate
open Moderate.Pressure (outer volume level_le_one level_continuous excess_deriv_plane
  excess_slope_plane plane)

variable {N : ℕ+} {β : ℝ} {a b c : Fin N} {k : ℕ} {u s h : ℝ}

theorem split_power (hu : 0 < u) : u ^ (Q - 4) * u ^ 4 = u ^ Q := by
  rw [← Real.rpow_natCast u 4, ← Real.rpow_add hu]
  norm_num

namespace Frame

variable (w : Frame β a b c k u)
include w

theorem root (hs : s ∈ Icc 0 (u ^ (Q - 4))) :
    ∃ h ∈ Icc (u ^ 375) 1, h * level β a b k s h = u ^ Q := by
  have hu := w.pos
  obtain ⟨h, hh, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (continuous_id.mul (level_continuous (β := β) (a := a) (b := b) (k := k) s)).continuousOn
    (show u ^ Q ∈ Icc _ _ from ⟨by simp; positivity, by simpa using w.reach s hs⟩)
  change h * level β a b k s h = u ^ Q at he
  have h0 : u ^ 375 ≤ u ^ Q := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hu w.small (by norm_num [Q])
  exact ⟨h, ⟨h0.trans (he.symm.trans_le (mul_le_of_le_one_right hh.1 level_le_one)), hh.2⟩, he⟩

theorem along (hN : 8 ≤ N.val) (hab : a ≠ b) (hc : c ∈ outer a b)
    {H : ℝ → ℝ} (hH : ∀ t ∈ Icc 0 (u ^ (Q - 4)),
      H t ∈ Icc (u ^ 375) 1 ∧ H t * level β a b k t (H t) = u ^ Q) :
    ∀ ⦃s⦄, s ∈ Icc 0 (u ^ (Q - 4)) → excess β a b c k s (H s) ≤ u ^ 4 / 2 := by
  let d := u ^ (Q - 4)
  let f t := excess β a b c k t (H t)
  let g t x := 2 * excess β a b c k (2 * x - t) (H t)
  let f' t := 4 * (-((N : ℕ) / volume k * covariance
    (dyadicAction β a b k t (H t)) (square c) (plane a b)))
  have hu := w.pos
  have hd : 0 < d := by unfold d; positivity
  have hh (t : ℝ) (ht : t ∈ Icc 0 d) : 0 < H t :=
    (pow_pos hu 375).trans_le (hH t ht).1.1
  have hg (t : ℝ) (_ht : t ∈ Icc 0 d) : HasDerivAt (g t) (f' t) t := by
    have hc' := ((hasDerivAt_id' t).const_mul 2).sub_const t
    have he := excess_deriv_plane (β := β) (k := k) hab hc (2 * t - t) (H t)
    refine ((he.comp (h := fun x => 2 * x - t) t hc').const_mul 2).congr_deriv ?_
    simp only [show (2 : ℝ) * t - t = t by ring, f']
    ring
  have hf (t : ℝ) (ht : t ∈ Icc 0 d) (y : ℝ) (hy : y ∈ Icc 0 d) :
      (y - t) * (f y - f t) ∈ Icc 0 ((y - t) * (g t y - g t t)) := by
    have h1 := increment hN hab hc (hh y hy)
      (w.basic.level_nonneg ht.1 (hh t ht)) ((hH t ht).2.trans (hH y hy).2.symm)
    unfold f g
    rw [show (2 : ℝ) * t - t = t by ring, ← mul_sub, mul_left_comm, ← mul_assoc]
    exact h1
  let C := u ^ 4 / 4 / d
  let B t := u ^ 4 / 4 + C * t
  have hB (t : ℝ) : HasDerivAt B C t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul C).const_add (u ^ 4 / 4))
  have hB' (t : ℝ) (ht : t ∈ Icc 0 d) : B t ∈ Icc (u ^ 4 / 8) (u ^ 4 / 2) := by
    have hC : 0 ≤ C := by unfold C; positivity
    have he : C * d = u ^ 4 / 4 := div_mul_cancel₀ _ hd.ne'
    unfold B
    exact ⟨by linarith [mul_nonneg hC ht.1, pow_pos hu 4],
      by linarith only [mul_le_mul_of_nonneg_left ht.2 hC, he]⟩
  have hz := hH 0 ⟨le_rfl, hd.le⟩
  have h0 : f 0 ≤ B 0 := by simpa [f, B] using w.initial hab hc hz.1 hz.2
  have hbound (t : ℝ) (ht : t ∈ Ico 0 d) (he : f t = B t) : f' t < C := by
    have ht' := Ico_subset_Icc_self ht
    have hA : f t ∈ Icc (u ^ 4 / 8) (u ^ 4) := by
      rw [he]
      exact ⟨(hB' t ht').1, (hB' t ht').2.trans (by linarith [pow_pos hu 4])⟩
    have hv := w.active ht' (hH t ht').1 (hH t ht').2.le hA
    rw [(hH t ht').2] at hv
    have h1 := mul_le_mul_of_nonneg_left (excess_slope_plane
      (β := β) (k := k) (s := t) (h := H t) hab hc) (by norm_num : (0 : ℝ) ≤ 4)
    apply lt_of_le_of_lt h1
    rw [show C = u ^ 4 / 4 / d from rfl, lt_div_iff₀ hd]
    apply lt_of_mul_lt_mul_right _ (pow_pos hu 4).le
    have he' : d * u ^ 4 = u ^ Q := split_power hu
    linarith only [w.gain, mul_le_mul_of_nonneg_left hv
      (show (0 : ℝ) ≤ 4 * (N : ℕ) ^ 2 by positivity),
      congrArg (fun x => 4 * (N : ℕ) ^ 2 * spread β a b c k t (H t) * x) he']
  intro t ht
  exact (barrier_of_increments hg hf h0 hB hbound ht).trans (hB' _ ht).2

end Frame

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure
end
