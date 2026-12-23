module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Scale
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Radial potential kernels in three dimensions for which the product of the distance and the profile decreases. The masses of centred balls grow at most quadratically and dominate the masses of translated balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A radial kernel, infinite only at the origin, whose profile times the distance decreases. -/
structure Green (U : Space → ℝ≥0∞) : Prop where
  origin : U 0 = ∞
  finite : ∀ x, x ≠ 0 → U x ≠ ∞
  positive : ∀ x, U x ≠ 0
  continuous : Continuous U
  radial : ∀ x y, ‖x‖ = ‖y‖ → U x = U y
  dilate : ∀ c : ℝ, 1 ≤ c → ∀ x, U (c•x) ≤ (ENNReal.ofReal c)⁻¹ * U x
  unit : (∫⁻ x in ball 0 1, U x) ≠ ∞

/-- The mass of a centred ball. -/
def mass (U : Space → ℝ≥0∞) (t : ℝ) := ∫⁻ x in ball 0 t, U x

variable {U : Space → ℝ≥0∞} {x y z : Space} {s t c : ℝ}

namespace Green
variable (h : Green U)
include h

theorem neg (x : Space) : U (-x) = U x := h.radial _ _ (norm_neg x)

theorem swap (x y : Space) : U (x-y) = U (y-x) := h.radial _ _ (norm_sub_rev x y)

theorem antitone (hn : ‖x‖ ≤ ‖y‖) : U y ≤ U x := by
  rcases eq_or_ne x 0 with rfl|hx
  · rw [h.origin]; exact le_top
  have hp := norm_pos_iff.mpr hx
  have hc : 1 ≤ ‖y‖/‖x‖ := (one_le_div hp).mpr hn
  rw [h.radial y ((‖y‖/‖x‖)•x) (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne'])]
  refine (h.dilate _ hc x).trans (mul_le_of_le_one_left' ?_)
  exact ENNReal.inv_le_one.mpr (ENNReal.one_le_ofReal.mpr hc)

omit h in
theorem mass_mono (hst : s ≤ t) : mass U s ≤ mass U t :=
  lintegral_mono_set (ball_subset_ball hst)

/-- Quadratic growth of the masses of centred balls. -/
theorem mass_dilate (hc : 1 ≤ c) (t : ℝ) : mass U (c*t) ≤ ENNReal.ofReal (c^2) * mass U t := by
  have hp := zero_lt_one.trans_le hc
  have hm := Measure.map_addHaar_smul (volume : Measure Space) hp.ne'
  have hd : Module.finrank ℝ Space = 3 := by simp
  rw [hd] at hm
  have hu := h.continuous.measurable
  have he : (∫⁻ x in ball 0 t, U (c•x)) =
      ENNReal.ofReal |(c^3)⁻¹| * mass U (c*t) := by
    have hpre : (fun x : Space => c•x) ⁻¹' ball 0 (c*t) = ball 0 t := by
      ext x
      simp only [mem_preimage,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hp.le,
        mul_lt_mul_iff_right₀ hp]
    rw [mass,← hpre,← setLIntegral_map measurableSet_ball hu (measurable_const_smul c),hm,
      Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
  have hle : (∫⁻ x in ball 0 t, U (c•x)) ≤ (ENNReal.ofReal c)⁻¹ * mass U t := by
    rw [mass,← lintegral_const_mul _ hu]
    exact lintegral_mono fun x => h.dilate c hc x
  rw [he,abs_of_pos (by positivity)] at hle
  have hk := mul_le_mul_right hle (ENNReal.ofReal (c^3))
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one,one_mul,← mul_assoc,← ENNReal.ofReal_inv_of_pos hp,
    ← ENNReal.ofReal_mul (by positivity)] at hk
  exact hk.trans_eq (by congr 2; field_simp)

theorem mass_finite (t : ℝ) : mass U t ≠ ∞ := by
  have hk := h.mass_dilate (le_max_right t 1) 1
  rw [mul_one] at hk
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.unit)
    ((mass_mono (le_max_left t 1)).trans hk)

theorem mass_pos (ht : 0 < t) : 0 < mass U t := by
  rw [mass,setLIntegral_pos_iff h.continuous.measurable]
  have : Function.support U = univ := eq_univ_of_forall h.positive
  rw [this,univ_inter]
  exact measure_ball_pos _ _ ht

/-- The masses of centred balls form a weak scale. -/
theorem scale : Scale (fun t => (mass U t).toReal) := by
  refine ⟨fun t ht => ENNReal.toReal_pos (h.mass_pos ht).ne' (h.mass_finite t),
    fun l t hl hlt => ?_⟩
  have ht := hl.trans_le hlt
  have hp := ENNReal.toReal_pos (h.mass_pos ht).ne' (h.mass_finite t)
  refine ⟨?_,(div_le_one hp).mpr (ENNReal.toReal_mono (h.mass_finite t) (mass_mono hlt))⟩
  rw [le_div_iff₀ hp]
  have hk := h.mass_dilate ((one_le_div hl).mpr hlt) l
  rw [div_mul_cancel₀ _ hl.ne'] at hk
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.mass_finite l)) hk
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hr
  calc (l/t)^2 * (mass U t).toReal ≤ (l/t)^2 * ((t/l)^2 * (mass U l).toReal) := by gcongr
    _ = _ := by field_simp

theorem mass_center (z : Space) (t : ℝ) : (∫⁻ y in ball z t, U (y-z)) = mass U t := by
  have hu : Measurable fun y => U (y-z) := h.continuous.measurable.comp (measurable_id.sub_const z)
  rw [mass,← lintegral_indicator measurableSet_ball,← lintegral_indicator measurableSet_ball,
    ← lintegral_add_right_eq_self _ z]
  refine lintegral_congr fun y => ?_
  simp only [indicator,mem_ball,dist_eq_norm,sub_zero,add_sub_cancel_right]

/-- A translated ball has at most the mass of the centred one. -/
theorem mass_translate (x z : Space) (t : ℝ) : (∫⁻ y in ball x t, U (y-z)) ≤ mass U t := by
  have hu : Measurable fun y => U (y-z) := h.continuous.measurable.comp (measurable_id.sub_const z)
  rw [← h.mass_center z t]
  rcases le_or_gt t 0 with ht|ht
  · rw [ball_eq_empty.mpr ht,setLIntegral_empty]; exact zero_le
  let A := ball x t
  let B := ball z t
  have hv : volume (A \ B) = volume (B \ A) := by
    have hA := measure_inter_add_sdiff (μ := volume) A (measurableSet_ball : MeasurableSet B)
    have hB := measure_inter_add_sdiff (μ := volume) B (measurableSet_ball : MeasurableSet A)
    have hAB : volume A = volume B := by
      exact (Measure.addHaar_ball_center volume x t).trans (Measure.addHaar_ball_center volume z t).symm
    have hf : volume (A ∩ B) ≠ ∞ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
    rw [← hAB,← hA,inter_comm B A] at hB
    exact (ENNReal.add_right_inj hf).mp hB.symm
  obtain ⟨e,he⟩ := exists_norm_eq Space ht.le
  rw [← lintegral_inter_add_sdiff _ A (measurableSet_ball : MeasurableSet B),
    ← lintegral_inter_add_sdiff _ B (measurableSet_ball : MeasurableSet A),inter_comm B A]
  refine add_le_add le_rfl ?_
  calc (∫⁻ y in A \ B, U (y-z)) ≤ ∫⁻ _ in A \ B, U e :=
        setLIntegral_mono measurable_const fun y hy => h.antitone (by
          rw [he,← dist_eq_norm]; exact not_lt.mp hy.2)
    _ = ∫⁻ _ in B \ A, U e := by rw [setLIntegral_const,setLIntegral_const,hv]
    _ ≤ ∫⁻ y in B \ A, U (y-z) := setLIntegral_mono hu fun y hy => h.antitone (by
          rw [he,← dist_eq_norm]; exact (mem_ball.mp hy.1).le)

end Green

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
