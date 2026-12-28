module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Visit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Ratio

/-! Single exterior vertex in `xy-cft/separated/outer.md` (1). A dipole
that first reaches the common exterior spin pays one arm from each end.
Before that hit, the holding times on the two graphs agree and deleting
the exterior spin only increases the relative terminal vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Ghost

open NonGaussian Bridge Bridge.Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : Graph I E) (o b : I)

def mask (o i : I) : ℝ := if i = o then 0 else 1

omit [Fintype I] in
theorem mask_mem : 0 ≤ mask o ∧ mask o ≤ 1 := by
  constructor <;> intro i <;> simp only [mask, Pi.zero_apply, Pi.one_apply] <;> split <;> norm_num

omit [Fintype I] in
private theorem mask_update {i : I} (hi : i ≠ o) (q : I → ℝ) (t : ℝ) :
    mask o * Function.update q i t = Function.update (mask o * q) i t := by
  funext j
  by_cases hj : j = i
  · simp [hj, mask, hi]
  simp only [Pi.mul_apply, Function.update_of_ne hj]

private def gap (i : I) (q : I → ℝ) : ℝ :=
  (q o * source g q i b - pairSource g q i b o) * vacuum g (mask o) -
    q o * source g (mask o * q) i b * vacuum g 1

private theorem continuous_gap (i : I) : Continuous (gap g o b i) :=
  ((((continuous_apply o).mul (continuous_source g i b)).sub
    (continuous_pairSource g i b o)).mul continuous_const).sub
      (((continuous_apply o).mul ((continuous_source g i b).comp
        (continuous_const.mul continuous_id))).mul continuous_const)

private theorem terminal {q : I → ℝ} (hq : 0 ≤ q) (hQ : q ≤ 1) (i : I) :
    (∫ t in (0 : ℝ)..q i, vacuum g (Function.update q i t)) * vacuum g (mask o) ≤
      (∫ t in (0 : ℝ)..q i, vacuum g (mask o * Function.update q i t)) * vacuum g 1 := by
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  have hu := continuous_section q i
  refine intervalIntegral.integral_mono_on (show 0 ≤ q i from hq i)
    ((((continuous_vacuum g).comp hu).mul continuous_const).intervalIntegrable _ _)
    ((((continuous_vacuum g).comp (continuous_const.mul hu)).mul
      continuous_const).intervalIntegrable _ _) ?_
  intro t ht
  exact Prediction.vacuum_cross g (mask_mem o).1 (mask_mem o).2
    (update_nonneg hq i ht.1) ((update_le q i ht.2).trans hQ)

private theorem gap_step {q : I → ℝ} (hq : 0 ≤ q) (hQ : q ≤ 1)
    {i : I} (hi : i ≠ o) :
    gap g o b i q ≤
      ∑ j, g.jump i j * ∫ t in (0 : ℝ)..q i, gap g o b j (Function.update q i t) := by
  have hmq : 0 ≤ mask o * q := fun j => mul_nonneg ((mask_mem o).1 j) (hq j)
  have hm : (mask o * q) i = q i := by simp [mask,hi]
  have he (j : I) :
      (∫ t in (0 : ℝ)..q i, gap g o b j (Function.update q i t)) =
      (q o * (∫ t in (0 : ℝ)..q i, source g (Function.update q i t) j b) -
        ∫ t in (0 : ℝ)..q i, pairSource g (Function.update q i t) j b o) * vacuum g (mask o) -
      q o * (∫ t in (0 : ℝ)..q i, source g (Function.update (mask o * q) i t) j b) *
        vacuum g 1 := by
    have ha := (continuous_source g j b).comp (continuous_section q i)
    have hb := (continuous_pairSource g j b o).comp (continuous_section q i)
    have hc := (continuous_source g j b).comp (continuous_section (mask o * q) i)
    simp only [gap, Function.update_of_ne hi.symm, mask_update o hi]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · exact (continuous_const.mul ha).intervalIntegrable _ _
    · exact hb.intervalIntegrable _ _
    · exact (((continuous_const.mul ha).sub hb).mul continuous_const).intervalIntegrable _ _
    · exact ((continuous_const.mul hc).mul continuous_const).intervalIntegrable _ _
  have hv := terminal g o hq hQ i
  simp_rw [mask_update o hi] at hv
  rw [gap, source_step g q hq, pairSource_before_visit g hq i b o hi,
    source_step g (mask o * q) hmq, hm]
  simp only [he, mul_sub, mul_add, ← mul_assoc (g.jump i _), mul_comm (g.jump i _) (q o),
    mul_assoc (q o), ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  by_cases h : i = b
  · simp only [ite_eq_left h]
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ q o from hq o)]
  simp only [ite_eq_right h, mul_zero, zero_add]
  linarith only

/-- The exact one-vertex remainder is bounded by the charge-two
insertion, before the latter is bounded by two separate arms. -/
theorem delete_charge (a : I) :
    response g 1 a b ≤ response g (mask o) a b + pairResponse g 1 a b o := by
  have h : gap g o b a 1 ≤ 0 := by
    refine subsolution_nonpos g (continuous_gap g o b) zero_le_one ?_ a
    intro q hq hQ i
    by_cases hi : i = o
    · left
      rw [gap,hi,pairSource_at_start,sub_self,zero_mul,zero_sub]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (hq o)
        (source_nonneg g _ _ _)) (vacuum_pos g _).le)
    exact .inr (gap_step g o b hq hQ hi)
  rw [gap, Pi.one_apply, one_mul, one_mul, mul_one, sub_nonpos] at h
  rw [← sub_le_iff_le_add, response_eq, response_eq, pairResponse, ← sub_div,
    div_le_div_iff₀ (vacuum_pos g _) (vacuum_pos g _)]
  exact h

theorem delete (a : I) :
    response g 1 a b ≤ response g (mask o) a b +
      response g 1 a o * response g 1 o b :=
  (delete_charge g o b a).trans (add_le_add_right (pairResponse_le_product g zero_le_one a b o) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Ghost
end
