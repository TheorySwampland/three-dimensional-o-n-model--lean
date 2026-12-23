module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Count

/-! Limits of the readings of k chains with at most two double windows. The coefficient of k(k-1) is the product of the two mean times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open MeasureTheory Filter Set
open scoped ENNReal Topology
open Signed (Trial Sequence)
variable {J : Type} [Fintype J] [DecidableEq J] {ι : Type} {U : Ultrafilter ι}
  {A : ι → Trial J} {a b : J} {x y z R : ℝ}

theorem power_limit (h : Sequence A U) (k : ℕ) :
    Tendsto (fun i => (A i).power k) U (𝓝 1) := tendsto_pi_nhds.mp h.masses k

theorem lost (h : Sequence A U) (k : ℕ) (S T : Finset J) :
    Tendsto (fun i => (A i).remainder k T S) U (𝓝 0) := h.discard (h.preserve _) k T

theorem no_mark (h : Sequence A U) (k : ℕ) :
    Tendsto (fun i => (A i).joint k ∅ 1) U (𝓝 1) := by
  refine ((power_limit h k).sub (lost h k ∅ ∅)).congr' (.of_forall fun i => ?_) |>.trans_eq (by simp)
  rw [(A i).joint_sum,Finset.powerset_empty,Finset.sum_singleton,Finset.sdiff_self,
    show (A i).read ∅ 1 = 1 from Panel.background_empty ..,mul_one]
  congr 1
  simp only [Trial.moment,Marks.moment,Marks.total,Finset.prod_empty,integral_const,
    Marks.family_real _ (A i).ordinary,smul_eq_mul,mul_one]
  rfl

theorem component_one (h : Sequence A U) {S : Finset J} (hS : S.Nonempty)
    (hx : Tendsto (fun i => (A i).moment 1 S) U (𝓝 x)) (k : ℕ) :
    Tendsto (fun i => (A i).component S 1 k) U (𝓝 x) := by
  obtain ⟨c,hc⟩ := h.component_limit S 1
  have h₀ := hc 0
  simp only [part_one _ hS] at h₀
  rw [tendsto_nhds_unique hx h₀]
  exact hc k

theorem moment_one (h : Sequence A U)
    (hx : Tendsto (fun i => (A i).moment 1 {a}) U (𝓝 x)) (k : ℕ) :
    Tendsto (fun i => (A i).moment k {a}) U (𝓝 (k*x)) := by
  refine ((component_one h (Finset.singleton_nonempty a) hx (k-1)).const_mul (k:ℝ)).congr fun i => ?_
  rw [show (A i).moment k {a} = _ from Marks.moment_choose _ (A i).ordinary (A i).unit
    (A i).double {a} k,Finset.card_singleton,Finset.sum_range_succ,Finset.sum_range_one,
    show Marks.part (A i).graph (A i).w (A i).W {a} 0 (k-0) = 0 from
      part_zero (A i) (Finset.singleton_nonempty a) _,mul_zero,zero_add,Nat.choose_one_right]

theorem one_mark (h : Sequence A U)
    (hx : Tendsto (fun i => (A i).moment 1 {a}) U (𝓝 x)) (k : ℕ) :
    Tendsto (fun i => (A i).joint k {a} 1) U (𝓝 (k*x)) := by
  have ht := ((moment_one h hx k).sub (lost h k ∅ {a})).sub (lost h k {a} ∅)
  rw [sub_zero,sub_zero] at ht
  refine ht.congr fun i => ?_
  rw [(A i).joint_sum,show ({a} : Finset J).powerset = {∅,{a}} by
      ext T; simp [Finset.subset_singleton_iff],
    Finset.sum_pair (Finset.singleton_nonempty a).ne_empty.symm,Finset.sdiff_empty,Finset.sdiff_self,
    show (A i).read {a} 1 = 0 from single_vacuum ..,
    show (A i).read ∅ 1 = 1 from Panel.background_empty ..]
  ring

/-- Marks carried by two different chains are asymptotically independent. -/
theorem independent (h : Sequence A U)
    (hx : Tendsto (fun i => (A i).moment 1 {a}) U (𝓝 x))
    (hy : Tendsto (fun i => (A i).moment 1 {b}) U (𝓝 y)) :
    Tendsto (fun i => ∫ r, (A i).product {a} r * (A i).joint 1 {b} r ∂(A i).law 1) U
      (𝓝 (x*y)) := by
  have hj := one_mark h hy 1
  rw [Nat.cast_one,one_mul] at hj
  have ht := (hx.mul hj).sub (h.loss 1 1 {a} {b})
  rw [sub_zero] at ht
  refine ht.congr fun i => ?_
  have hf := (A i).falls_joint 1 {b}
  have hp := Marks.ensemble_integrable (A i).graph (A i).ordinary 1
    (Marks.total_cont (A i).W {a} 1)
  have hq : Integrable (fun r => (A i).product {a} r * (A i).joint 1 {b} r) ((A i).law 1) :=
    Marks.ensemble_integrable _ (A i).ordinary 1 ((Marks.total_cont ..).mul hf.cont)
  rw [Trial.loss]
  simp_rw [mul_sub]
  rw [integral_sub (hp.mul_const _) hq,integral_mul_const]
  exact sub_sub_cancel _ _

theorem moment_two (h : Sequence A U) (hab : a ≠ b)
    (hx : Tendsto (fun i => (A i).moment 1 {a}) U (𝓝 x))
    (hy : Tendsto (fun i => (A i).moment 1 {b}) U (𝓝 y))
    (hz : Tendsto (fun i => (A i).moment 1 {a,b}) U (𝓝 z)) (k : ℕ) :
    Tendsto (fun i => (A i).moment k {a,b}) U (𝓝 (k*z + k*(k-1)*(x*y))) := by
  have hn : ({a,b} : Finset J).Nonempty := ⟨a,by simp⟩
  obtain ⟨c,hc⟩ := h.component_limit {a,b} 2
  have h₀ := hc 0
  simp only [part_two _ hab] at h₀
  have he := tendsto_nhds_unique h₀ ((independent h hx hy).add (independent h hy hx))
  have ht := ((component_one h hn hz (k-1)).const_mul (k:ℝ)).add
    ((hc (k-2)).const_mul (k.choose 2:ℝ))
  rw [he,show (k:ℝ)*z + (k.choose 2:ℝ)*(x*y+y*x) = k*z + k*(k-1)*(x*y) by
    rw [Nat.cast_choose_two]; ring] at ht
  refine ht.congr fun i => ?_
  rw [show (A i).moment k {a,b} = _ from Marks.moment_choose _ (A i).ordinary (A i).unit
    (A i).double {a,b} k,Finset.card_pair hab,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_one,show Marks.part (A i).graph (A i).w (A i).W {a,b} 0 (k-0) = 0 from
      part_zero (A i) hn _,mul_zero,zero_add,Nat.choose_one_right]

theorem two_marks (h : Sequence A U) (hab : a ≠ b)
    (hR : Tendsto (fun i => (A i).read {a,b} 1) U (𝓝 R))
    (hx : Tendsto (fun i => (A i).moment 1 {a}) U (𝓝 x))
    (hy : Tendsto (fun i => (A i).moment 1 {b}) U (𝓝 y))
    (hz : Tendsto (fun i => (A i).moment 1 {a,b}) U (𝓝 z)) (k : ℕ) :
    Tendsto (fun i => (A i).joint k {a,b} 1) U (𝓝 (R + k*z + k*(k-1)*(x*y))) := by
  have ht := (((((power_limit h k).mul hR).sub (lost h k {a,b} ∅)).sub (lost h k {b} {a})).sub
    (lost h k {a} {b})).add ((moment_two h hab hx hy hz k).sub (lost h k ∅ {a,b}))
  rw [show 1*R-0-0-0+((k:ℝ)*z+k*(k-1)*(x*y)-0) = R+k*z+k*(k-1)*(x*y) by ring] at ht
  refine ht.congr fun i => ?_
  rw [(A i).joint_sum,← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _),pair_subsets,
    Finset.sum_insert (single_free hab),Finset.sum_insert (second_free hab),Finset.sum_singleton,
    pair_left hab,pair_right hab,Finset.sdiff_empty,Finset.sdiff_self,
    show (A i).read {a} 1 = 0 from single_vacuum ..,
    show (A i).read {b} 1 = 0 from single_vacuum ..,
    show (A i).read ∅ 1 = 1 from Panel.background_empty ..,
    show (A i).moment k ∅ = (A i).power k by
      simp only [Trial.moment,Marks.moment,Marks.total,Finset.prod_empty,integral_const,
        Marks.family_real _ (A i).ordinary,smul_eq_mul,mul_one]
      rfl]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end
