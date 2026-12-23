module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Reading

/-! Recursions for the readings with no prescribed leg, with one leg at x and with a double leg at x. The double leg can close on two halves of one marked site, which gives the ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {q r : I → ℝ} {F : Reading I} (a ψ b d : I → ℝ) (α β m : ℕ) (x : I)

/-- No prescribed leg. -/
abbrev zeroth := word g a ψ b α β m 0 0

/-- One negative leg at x. -/
abbrev first := word g a ψ b α β m 0 (Pi.single x 1)

/-- Two negative legs at x. -/
abbrev second := word g a ψ b α β m 0 (Pi.single x 1 + Pi.single x 1)

theorem first_eq (hq : 0 ≤ q) :
    first g a ψ b α β m x q =
      α * act (mix g (spot x) a) (zeroth g a ψ b (α-1) β m) q +
      2 * m * β * act (arm g (spot x) ψ b) (zeroth g a ψ b α (β-1) (m-1)) q := by
  have hh := open_negative g a ψ b α β m 0 hq x
  simp only [zero_add] at hh
  have hs : ∑ c, ENNReal.ofReal (ψ c) *
      act (bare g x c) (word g a ψ b α β (m-1) (Pi.single c 1) 0) q =
      β * act (arm g (spot x) ψ b) (zeroth g a ψ b α (β-1) (m-1)) q := by
    rw [act_arm g _ _ _ (measurable_word ..),Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [act_both,mul_left_comm]
    congr 1
    rw [← act_scale _ (measurable_act _ (measurable_word ..))]
    exact Marks.congr _ hq fun r hr _ => by
      rw [open_positive g a ψ b α β (m-1) 0 hr c]
      simp
  rw [first,hh,hs,mul_assoc _ (β:ℝ≥0∞)]

theorem second_eq (hq : 0 ≤ q) :
    second g a ψ b α β m x q =
      α * act (mix g (spot x) a) (first g a ψ b (α-1) β m x) q +
      2 * m * β * act (arm g (spot x) ψ b) (first g a ψ b α (β-1) (m-1) x) q +
      2 * m * act (ring g x ψ) (zeroth g a ψ b α β (m-1)) q := by
  have hm : Measurable (first g a ψ b α (β-1) (m-1) x) := measurable_word ..
  have hz : Measurable (zeroth g a ψ b α β (m-1)) := measurable_word ..
  have hs : ∑ c, ENNReal.ofReal (ψ c) *
      act (bare g x c) (word g a ψ b α β (m-1) (Pi.single c 1) (Pi.single x 1)) q =
      β * act (arm g (spot x) ψ b) (first g a ψ b α (β-1) (m-1) x) q +
        act (ring g x ψ) (zeroth g a ψ b α β (m-1)) q := by
    rw [act_arm g _ _ _ hm,act_ring g _ _ hz,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [act_both,mul_left_comm (β:ℝ≥0∞),← mul_add]
    congr 1
    rw [← act_scale _ (measurable_act _ hm),← act_add _ ((measurable_act _ hm).const_mul _)]
    exact Marks.congr _ hq fun r hr _ => by
      rw [open_positive g a ψ b α β (m-1) _ hr c,
        Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun e _ he => by
          rw [Pi.single_eq_of_ne he,Nat.cast_zero,zero_mul],
        Pi.single_eq_same,Nat.cast_one,one_mul,tsub_self]
  rw [second,open_negative g a ψ b α β m _ hq x,hs,mul_add,add_assoc,mul_assoc _ (β:ℝ≥0∞)]

theorem act_start (h : I → ℝ) (q : I → ℝ) (F : Reading I) :
    ∑ x, ENNReal.ofReal (b x) * act (mix g (spot x) h) F q = act (mix g b h) F q := by
  rw [mix_apply]
  exact Finset.sum_congr rfl fun x _ => by rw [act_spot]

theorem arm_start (hF : Measurable F) (q : I → ℝ) :
    ∑ x, ENNReal.ofReal (d x) * act (arm g (spot x) ψ b) F q = act (arm g d ψ b) F q := by
  simp only [act_arm g _ _ _ hF,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [act_end,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [act_both,mul_left_comm]

theorem zeroth_succ (hq : 0 ≤ q) :
    zeroth g a ψ b α (β+1) m q =
      α * act (mix g b a) (zeroth g a ψ b (α-1) β m) q +
      2 * m * β * act (arm g b ψ b) (zeroth g a ψ b α (β-1) (m-1)) q := by
  have hh : zeroth g a ψ b α (β+1) m q = ∑ x, ENNReal.ofReal (b x) * first g a ψ b α β m x q := by
    simp only [zeroth,first,word,lab,add_zero]
    rw [tally_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [tally_mul]
  rw [hh]
  simp only [first_eq g a ψ b α β m _ hq,mul_add,Finset.sum_add_distrib]
  simp only [mul_left_comm (ENNReal.ofReal _) (α:ℝ≥0∞),
    mul_left_comm (ENNReal.ofReal _) (2 * (m:ℝ≥0∞) * β),← Finset.mul_sum]
  rw [arm_start g ψ b b (measurable_word ..),act_start g b a]

/-- An additional positive leg in the window d, with one negative leg at x. -/
theorem extra_first (hq : 0 ≤ q) :
    ∑ c, ENNReal.ofReal (d c) * word g a ψ b α β m (Pi.single c 1) (Pi.single x 1) q =
      β * act (mix g d b) (first g a ψ b α (β-1) m x) q +
      act (mix g d (spot x)) (zeroth g a ψ b α β m) q := by
  rw [act_end,mix_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [open_positive g a ψ b α β m _ hq c,
    Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun e _ he => by
      rw [Pi.single_eq_of_ne he,Nat.cast_zero,zero_mul],
    Pi.single_eq_same,Nat.cast_one,one_mul,tsub_self,mul_add,act_spot,mul_left_comm]

/-- An additional positive leg in the window d, with a double leg at x. -/
theorem extra_second (hq : 0 ≤ q) :
    ∑ c, ENNReal.ofReal (d c) *
        word g a ψ b α β m (Pi.single c 1) (Pi.single x 1 + Pi.single x 1) q =
      β * act (mix g d b) (second g a ψ b α (β-1) m x) q +
      2 * act (mix g d (spot x)) (first g a ψ b α β m x) q := by
  rw [act_end,mix_apply,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [open_positive g a ψ b α β m _ hq c,
    Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun e _ he => by
      rw [Pi.add_apply,Pi.single_eq_of_ne he,add_zero,Nat.cast_zero,zero_mul],
    Pi.add_apply,Pi.single_eq_same,add_tsub_cancel_right,mul_add,act_spot,mul_left_comm]
  congr 1
  rw [mul_left_comm]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
