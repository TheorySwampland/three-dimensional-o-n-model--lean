module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor.Pole
public import ONModel3D.StatisticalMechanics.LeeYang.Closed

/-! The numerator in a positive-residue expansion is real-rooted, even
when the denominator has multiple roots. This supplies the second row of
the comparison without a simplicity assumption on the approximants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor

open Polynomial
open LeeYang (splits_iff_complex_roots)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole (Resolves blade mul_blade)

variable {p q : ℝ[X]}

private theorem ratio (d : ℝ → ℝ) (he : q = ∑ a ∈ p.roots.toFinset, C (d a) * blade p a)
    {z : ℂ} (hz : z.im ≠ 0) (hp : aeval z p ≠ 0) :
    aeval z q / aeval z p = ∑ a ∈ p.roots.toFinset, (d a:ℂ) / (z-a) := by
  rw [he, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hr := isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha)
  have hn : z - (a:ℂ) ≠ 0 := sub_ne_zero.mpr fun h => hz (by rw [h, Complex.ofReal_im])
  have hb := congrArg (aeval (R := ℝ) z) (mul_blade hr)
  simp only [map_mul, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap] at hb ⊢
  rw [div_eq_div_iff hp hn, mul_assoc, mul_comm _ (z-a), hb]

theorem numerator_splits (h : Resolves p q) (hs : p.Splits) (hp : p ≠ 0)
    (hq : q ≠ 0) : q.Splits := by
  obtain ⟨d,hd,he⟩ := h
  refine (splits_iff_complex_roots hq).mpr fun z hz => ?_
  by_contra hn
  have hpz := mt ((splits_iff_complex_roots hp).mp hs z) hn
  have hr := congrArg Complex.im (ratio d he hn hpz)
  rw [hz, zero_div, Complex.zero_im, Complex.im_sum] at hr
  have hex : ∃ a ∈ p.roots.toFinset, 0 < d a := by
    by_contra! h
    apply hq
    rw [he]
    exact Finset.sum_eq_zero fun a ha => by rw [le_antisymm (h a ha) (hd a ha), map_zero, zero_mul]
  have hb : 0 < ∑ a ∈ p.roots.toFinset, d a / Complex.normSq (z-a) := by
    refine Finset.sum_pos' (fun a ha => div_nonneg (hd a ha) (Complex.normSq_nonneg _)) ?_
    obtain ⟨a,ha,hda⟩ := hex
    have hh : z - (a:ℂ) ≠ 0 := sub_ne_zero.mpr fun h => hn (by rw [h, Complex.ofReal_im])
    exact ⟨a,ha,div_pos hda (Complex.normSq_pos.mpr hh)⟩
  apply (mul_ne_zero (neg_ne_zero.mpr hn) hb.ne')
  rw [Finset.mul_sum, hr]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.div_im, Complex.ofReal_im, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
  ring

theorem derivative_ne_zero (hs : p.Splits) (hd : p.natDegree ≠ 0)
    (hp : ∀ t : ℝ, 0 ≤ t → p.eval t ≠ 0) : p.derivative.eval 0 ≠ 0 := by
  classical
  have h : 0 < p.derivative.eval 0 / p.eval 0 := by
    rw [hs.eval_derivative_div_eval_of_ne_zero (hp 0 le_rfl), Finset.sum_multiset_map_count]
    refine Finset.sum_pos (fun a ha => ?_) (Multiset.toFinset_nonempty.mpr (hs.roots_ne_zero hd))
    have ha' := Multiset.mem_toFinset.mp ha
    have hn : a < 0 := lt_of_not_ge fun h => hp a h (isRoot_of_mem_roots ha')
    rw [nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr (Multiset.count_pos.mpr ha')) (one_div_pos.mpr (sub_pos.mpr hn))
  exact fun he => h.ne' (by rw [he,zero_div])

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor
end
