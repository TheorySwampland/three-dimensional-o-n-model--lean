module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Second
import Mathlib.Tactic

/-! The conditional covariance of a first rotation and a score.
The sign-independent part vanishes. Each of the remaining two-site
terms is charged at either endpoint of its support. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset MeasureTheory
open Sign (axis action)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {N : ℕ+} {β h K : ℝ} {p : Site →+ T} {a : T → T → ℝ}
  {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

omit [Fintype T] in
theorem bit_val_reading (N : ℕ+) (p : Site →+ T) (j x : T) :
    Reading (fun (σ : T → Spin N) ε => bit j ε * val x σ ε) (near p j ∪ near p x) 1 := by
  refine ⟨fun ε => continuous_const.mul (continuous_val x ε),fun σ => ?_⟩
  exact ((local_bit j).mul (val_local x σ)).mono
    (union_subset_union (singleton_subset_iff.mpr (near_self p j))
      (singleton_subset_iff.mpr (near_self p x))) (by norm_num)

theorem Budget.bound_drift (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β) (hh : |h| ≤ 1)
    (c : Fin N) (i j : T) :
    Bound μ (fun σ => cov (action β p h) σ (drift c j σ) (score β p h c i σ))
      (4 * scale β * (Conditional.wide p a i j + 49 * K / Fintype.card T)) := by
  let H := action (N := N) β p h
  let R := Conditional.wide p a
  let g x (σ : T → Spin N) := cov H σ (fun ε => bit j ε * val x σ ε) (score β p h c i σ)
  have hs := scale_nonneg hb
  have hx (x : T) : Bound μ (g x) (2 * scale β * (R i j + R i x)) := by
    refine (ha.bound_cov hb (bit_val_reading N p j x) (score_reading hb hh p c i)
      zero_le_one hs).mono ?_
    rw [one_mul,show R i j = R j i from (ha.wide p).symm i j,
      show R i x = R x i from (ha.wide p).symm i x]
    exact mul_le_mul_of_nonneg_left (ha.rect_union _ _ _) (by positivity)
  have he (σ : T → Spin N) :
      cov H σ (drift c j σ) (score β p h c i σ) =
        (-2 * (σ j).val c) * (∑ x, g x σ) / Fintype.card T := by
    have hd : (fun ε => bit j ε * total σ ε) = fun ε => ∑ x, bit j ε * val x σ ε :=
      funext fun ε => mul_sum _ _ _
    unfold drift
    rw [cov_div,cov_mul,cov_sub,cov_const,cov_mul,hd,cov_sum]
    unfold g
    ring
  change Bound μ (fun σ => cov H σ (drift c j σ) (score β p h c i σ)) _
  simp_rw [he]
  have hg := Bound.sum (s := univ) (a := fun x => 2 * scale β * (R i j + R i x))
    (f := g) fun x _ => hx x
  have ht (σ : T → Spin N) : |-2 * (σ j).val c| ≤ 2 := by
    rw [abs_mul,abs_neg,abs_two]
    exact mul_le_of_le_one_right zero_le_two (spin_le _ _)
  refine ((hg.mul (by fun_prop : Continuous fun σ : T → Spin N => -2 * (σ j).val c)
    zero_le_two ht).div_nat Fintype.card_pos).mono ?_
  have hv : 0 < (Fintype.card T : ℝ) := by positivity
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) ((ha.wide p).row i)) (by positivity)) zero_le_two) hv.le).trans_eq ?_
  unfold R
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
