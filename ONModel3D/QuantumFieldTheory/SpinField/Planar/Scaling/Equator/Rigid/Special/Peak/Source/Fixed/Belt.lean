module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Cut
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Average over a full fixed annulus whose inner and outer radii
are reciprocal. This allows the chord window to be kept intact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed

open Filter Real Set Metric MeasureTheory
open Equator.Quiet.Profile.Insertion (cut cut_one cut_mem cut_smooth cut_zero cut_compact)
open QFTInfra.Foundation (Point)

variable {A R : ℝ} {f : Point 2 → ℝ}
private theorem location (hR : 1 ≤ R) (ha : 0 < A) (hr : 1000*A ≤ R⁻¹)
    (hs : ∀ x, f x ≠ 0 → ‖x‖ ∈ Icc (2*R⁻¹) (R/2)) (c v : Point 2)
    (h : cut (1/32) v * f (c+A • v) ≠ 0) :
    ‖c‖ ∈ Icc R⁻¹ R ∧ ‖v‖ ≤ 1 := by
  have hv : ‖v‖ ≤ 1 := by
    by_contra! hh
    exact (left_ne_zero_of_mul h) (cut_zero (by norm_num : (0:ℝ) < 1/32) (by linarith only [hh]))
  obtain ⟨hl,hu⟩ := hs _ (right_ne_zero_of_mul h)
  have he : ‖A • v‖ ≤ A := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact mul_le_of_le_one_right ha.le hv
  have hh := norm_sub_le (c+A • v) (A • v)
  rw [add_sub_cancel_right] at hh
  exact ⟨⟨by linarith only [ha,hr,hl,he,norm_add_le c (A • v)],
    by linarith only [ha,hr,hu,he,hh,hR,inv_le_one_of_one_le₀ hR]⟩,hv⟩

private theorem average (hR : 1 ≤ R) (ha : 0 < A) (hr : 1000*A ≤ R⁻¹) (hf : Continuous f)
    (hs : ∀ x, f x ≠ 0 → ‖x‖ ∈ Icc (2*R⁻¹) (R/2)) :
    (∫ c, ∫ v, cut (1/32) v * f (c+A • v)) = (∫ v, cut (1/32) v) * ∫ x, f x := by
  let g := fun c v => cut (1/32) v * f (c+A • v)
  have hc : Continuous (Function.uncurry g) :=
    ((cut_smooth _).continuous.comp continuous_snd).mul
      (hf.comp (continuous_fst.add (continuous_snd.const_smul A)))
  have ht : HasCompactSupport (Function.uncurry g) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0:Point 2) R).prod (isCompact_closedBall (0:Point 2) 1)) ?_
    rintro ⟨c,v⟩ h
    obtain ⟨hx,hv⟩ := location hR ha hr hs c v h
    exact ⟨by simpa only [mem_closedBall,dist_zero_right] using hx.2,
      by simpa only [mem_closedBall,dist_zero_right] using hv⟩
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport ht),← integral_mul_const]
  simp only [g,integral_const_mul,integral_add_right_eq_self]

theorem belt :
    ∃ C ≥ (1:ℝ), ∀ A R E : ℝ, 1 ≤ R → 0 < A → 1000*A ≤ R⁻¹ → 0 ≤ E →
      ∀ f : Point 2 → ℝ, Continuous f → (∀ x, f x ≠ 0 → ‖x‖ ∈ Icc (2*R⁻¹) (R/2)) →
      (∀ c : Point 2, ‖c‖ ∈ Icc R⁻¹ R →
        |∫ v : Point 2, cut (1/32) v * f (c+A • v)| ≤ E) →
      |∫ x, f x| ≤ C * R^3 * E := by
  let m := ∫ v, cut (1/32) v
  have hm : 0 < m := by
    have h := (cut_smooth (1/32)).continuous
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) h
      (h.integrable_of_hasCompactSupport (cut_compact (by norm_num))) (fun v => (cut_mem _ _).1) ?_
    rw [cut_one (by norm_num : (0:ℝ) < 1/32) (by simp)]
    exact one_ne_zero
  let K := volume.real (closedBall (0:Point 2) 1) / m
  refine ⟨max 1 K,le_max_left ..,?_⟩
  intro A R E hR ha hr he f hf hs hl
  have hR₀ := zero_lt_one.trans_le hR
  let g := fun c : Point 2 => ∫ v, cut (1/32) v * f (c+A • v)
  have hz (c : Point 2) (hc : ‖c‖ ∉ Icc R⁻¹ R) : g c = 0 := by
    have hh (v : Point 2) : cut (1/32) v * f (c+A • v) = 0 :=
      Classical.byContradiction fun h => hc (location hR ha hr hs c v h).1
    simp only [g,hh,integral_zero]
  have hi : (∫ c in closedBall (0:Point 2) R, g c) = m * ∫ x, f x := by
    refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_) (average hR ha hr hf hs)
    intro c hc
    exact hz c fun h => hc (by simpa only [mem_closedBall,dist_zero_right] using h.2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) K) (pow_nonneg hR₀.le 3)) he)
  rw [← mul_le_mul_iff_right₀ hm,← abs_of_pos hm,← abs_mul,← hi,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := E) measure_closedBall_lt_top ?_).trans_eq ?_
  · intro c _
    rw [Real.norm_eq_abs]
    by_cases hc : ‖c‖ ∈ Icc R⁻¹ R
    · exact hl c hc
    rw [hz c hc,abs_zero]
    exact he
  rw [Measure.addHaar_real_closedBall' volume _ (by positivity),
    show Module.finrank ℝ (Point 2) = 3 by simp [Point],abs_of_pos hm]
  unfold K
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed
end
