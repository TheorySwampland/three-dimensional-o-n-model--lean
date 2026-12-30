module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Hit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Path
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk.Integral
import Mathlib.Tactic.Linarith

/-! The walks between two sites that never see a marked site have at most
the two-point mass from which the double charge at the mark is removed.
With a common exterior spin as the mark this is twice the transverse
correlation in the corresponding field. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open NonGaussian.Bridge NonGaussian.Bridge.Prediction MeasureTheory
open scoped ENNReal

variable {I E : Type} [Fintype E] [DecidableEq I] (g : NonGaussian.Bridge.Graph I E)

/-- More pinned sites leave less room for the walk. -/
theorem restricted_anti {S T : Finset I} (h : S ⊆ T) (Z : (I → ℝ) → ℝ) (a b : I) :
    restrictedMass g T Z a b ≤ restrictedMass g S Z a b := by
  unfold restrictedMass
  refine tsum_le_tsum fun w => ?_
  split
  · next hw => rw [ite_eq_left ⟨hw.1,fun i hi hs => hw.2 i hi (h hs)⟩]
  · exact zero_le

variable [Fintype I]

theorem misses_anti {S T : Finset I} (h : S ⊆ T) (a b : I) :
    misses g T a b ≤ misses g S a b :=
  ENNReal.div_le_div_right (restricted_anti g h _ a b) _

private def rest (b x : I) (i : I) (q : I → ℝ) : ℝ := source g q i b - pairSource g q i b x

omit [DecidableEq I] in
private theorem rest_cont (b x i : I) : Continuous (rest g b x i) :=
  (continuous_source g i b).sub (continuous_pairSource g i b x)

private theorem rest_nonneg (b x i : I) {q : I → ℝ} (hq : 0 ≤ q) (h : q ≤ 1) :
    0 ≤ rest g b x i q :=
  sub_nonneg.mpr ((pairSource_le_source g hq i b x).trans
    (mul_le_of_le_one_left (source_nonneg g q i b) (h x)))

private theorem rest_step {b x : I} (hb : b ≠ x) (i : I) {q : I → ℝ} (hq : 0 ≤ q) (h : q ≤ 1) :
    (∫ t in (0 : ℝ)..q i, Walk.stop b (vacuum g) i (Function.update q i t)) +
      ∑ j, (mask g {x}).jump i j * ∫ t in (0 : ℝ)..q i, rest g b x j (Function.update q i t) ≤
        rest g b x i q := by
  by_cases hi : i = x
  · subst i
    have h₀ : ∀ j, (mask g {x}).jump x j = 0 := fun j => by simp [mask_jump]
    simp only [h₀,zero_mul,Finset.sum_const_zero,add_zero,Walk.stop,ite_eq_right hb.symm,
      intervalIntegral.integral_zero]
    exact rest_nonneg g b x x hq h
  have hu : Continuous fun t : ℝ => Function.update q i t :=
    (continuous_update (A := fun _ : I => ℝ) i).comp (continuous_const.prodMk continuous_id)
  have hp (t : ℝ) (ht : t ∈ Set.Icc 0 (q i)) :
      0 ≤ Function.update q i t ∧ Function.update q i t ≤ 1 := by
    constructor <;> intro j <;> by_cases hj : j = i
    · subst j; simpa using ht.1
    · simpa [hj] using hq j
    · subst j; simpa using ht.2.trans (h _)
    · simpa [hj] using h j
  have hs (j : I) : (∫ t in (0 : ℝ)..q i, rest g b x j (Function.update q i t)) =
      (∫ t in (0 : ℝ)..q i, source g (Function.update q i t) j b) -
        ∫ t in (0 : ℝ)..q i, pairSource g (Function.update q i t) j b x :=
    intervalIntegral.integral_sub (((continuous_source g j b).comp hu).intervalIntegrable ..)
      (((continuous_pairSource g j b x).comp hu).intervalIntegrable ..)
  have ht : (∫ t in (0 : ℝ)..q i, Walk.stop b (vacuum g) i (Function.update q i t)) =
      if i = b then ∫ t in (0 : ℝ)..q i, vacuum g (Function.update q i t) else 0 := by
    by_cases he : i = b <;> simp [Walk.stop,he]
  rw [ht,rest,source_step g q hq i b,pairSource_before_visit g hq i b x hi,add_sub_assoc,
    ← Finset.sum_sub_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub,← hs,mask_jump]
  refine mul_le_mul_of_nonneg_right ?_ (intervalIntegral.integral_nonneg (hq i) fun t ht =>
    rest_nonneg g b x j (hp t ht).1 (hp t ht).2)
  split
  · exact g.jump_nonneg i j
  · exact le_rfl

theorem restricted_le {a b x : I} (ha : a ≠ x) (hb : b ≠ x) :
    restrictedMass g {x} (vacuum g) a b ≤
      ENNReal.ofReal (source g 1 a b - pairSource g 1 a b x) := by
  have hc := Walk.stop_continuous b (continuous_vacuum g)
  refine le_trans ?_ (Walk.series_le (mask g {x}) (T := Walk.last (Walk.stop b (vacuum g)))
    (F := Walk.lift (rest g b x)) (Walk.measurable_last hc) (Q := 1) ?_ a (initial 1)
    (show (0 : I → ℝ) ≤ 1 from zero_le_one) (le_refl (1 : I → ℝ)))
  · rw [restrictedMass,Walk.series]
    refine tsum_le_tsum fun w => ?_
    rw [Walk.run_stop,mask_run g {x} (by simpa using ha)]
    split
    · next h => rw [ite_eq_left h.1,ite_eq_left h.2]
    · exact zero_le
  · intro i h hh hQ
    have hn (j : I) (q : I → ℝ) (h₀ : 0 ≤ q) (h₁ : q ≤ h 0) : 0 ≤ rest g b x j q :=
      rest_nonneg g b x j h₀ (h₁.trans hQ)
    have hv (q : I → ℝ) (_ : 0 ≤ q) (_ : q ≤ h 0) : 0 ≤ Walk.stop b (vacuum g) i q := by
      unfold Walk.stop
      split
      · exact (vacuum_pos g q).le
      · exact le_rfl
    have hz : 0 ≤ h 0 i := hh i
    rw [Walk.step_real _ (rest_cont g b x) i h hh hn,Walk.last,
      show hold i (Walk.lift (Walk.stop b (vacuum g)) i) h = _ from hold_real i (hc i) h hh hv,
      ← ENNReal.ofReal_add]
    · exact ENNReal.ofReal_le_ofReal (rest_step g hb i hh hQ)
    · exact intervalIntegral.integral_nonneg hz fun t ht =>
        hv _ (record_nonneg (a := i) hh ht.1) (record_le ht.2)
    · exact Finset.sum_nonneg fun j _ => mul_nonneg ((mask g {x}).jump_nonneg i j)
        (intervalIntegral.integral_nonneg hz fun t ht =>
          hn j _ (record_nonneg (a := i) hh ht.1) (record_le ht.2))

/-- A walk that misses the mark costs the two-point mass minus the mass
of the double charge at the mark. -/
theorem misses_le {S : Finset I} {x : I} (hx : x ∈ S) (a b : I) :
    (misses g S a b).toReal ≤ response g 1 a b - pairResponse g 1 a b x := by
  have h₀ : 0 ≤ response g 1 a b - pairResponse g 1 a b x :=
    sub_nonneg.mpr ((pairResponse_le_response g zero_le_one a b x).trans_eq (one_mul _))
  refine ENNReal.toReal_le_of_le_ofReal h₀ ((misses_anti g (Finset.singleton_subset_iff.mpr hx) a b).trans ?_)
  by_cases h : a = x ∨ b = x
  · rw [misses,restrictedMass_zero g {x} _ (by simpa using h),ENNReal.zero_div]
    exact zero_le
  obtain ⟨ha,hb⟩ := not_or.mp h
  rw [misses,response_eq,pairResponse,← sub_div,ENNReal.ofReal_div_of_pos (vacuum_pos g 1)]
  exact ENNReal.div_le_div_right (restricted_le g ha hb) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
