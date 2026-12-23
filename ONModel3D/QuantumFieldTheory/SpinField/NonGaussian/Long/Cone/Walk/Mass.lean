module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Scale
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Tactic.Ring

/-! Ball masses of a radially decreasing kernel in three dimensions. Moving the center never increases the mass. A center at distance three radii loses at least half of it, by the volume of the doubled ball and the weak scale inequality alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric
open scoped ENNReal

abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {U : Space → ℝ≥0∞} {s t : ℝ} {x z : Space}

/-- The mass of a kernel in a centered ball. -/
def mass (U : Space → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := ∫⁻ y in ball 0 t, U y

/-- The mass of the same ball seen from `z`. -/
def seen (U : Space → ℝ≥0∞) (t : ℝ) (z : Space) : ℝ≥0∞ := ∫⁻ y in ball 0 t, U (y-z)

/-- A radially decreasing kernel with finite ball masses. Only the two weak
scale inequalities are used below. -/
structure Decreasing (U : Space → ℝ≥0∞) : Prop where
  measurable : Measurable U
  anti : ∀ y z, ‖y‖ ≤ ‖z‖ → U z ≤ U y
  finite : ∀ t, mass U t ≠ ∞
  scale : Scale fun t => (mass U t).toReal

theorem seen_zero (U : Space → ℝ≥0∞) (t : ℝ) : seen U t 0 = mass U t := by
  simp only [seen,mass,sub_zero]

theorem measurable_seen (hU : Measurable U) (t : ℝ) : Measurable (seen U t) := by
  unfold seen
  exact Measurable.lintegral_prod_right' (f := fun p : Space × Space => U (p.2-p.1))
    (hU.comp (measurable_snd.sub measurable_fst))

theorem seen_eq (U : Space → ℝ≥0∞) (t : ℝ) (z : Space) :
    seen U t z = ∫⁻ y in ball (-z) t, U y := by
  rw [seen,← lintegral_indicator measurableSet_ball,← lintegral_indicator measurableSet_ball,
    ← lintegral_add_right_eq_self _ z]
  refine lintegral_congr fun y => ?_
  have he : y+z ∈ ball (0:Space) t ↔ y ∈ ball (-z) t := by
    simp only [mem_ball,dist_eq_norm,sub_neg_eq_add,sub_zero]
  by_cases h : y ∈ ball (-z) t
  · rw [indicator_of_mem h,indicator_of_mem (he.mpr h),add_sub_cancel_right]
  · rw [indicator_of_notMem h,indicator_of_notMem (fun h' => h (he.mp h'))]

/-- The value which separates the inside of a ball from its outside. -/
def edge (U : Space → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := ⨆ y : {y : Space // t ≤ ‖y‖}, U y

theorem Decreasing.outside (_h : Decreasing U) {y : Space} (hy : t ≤ ‖y‖) : U y ≤ edge U t :=
  le_iSup (fun y : {y : Space // t ≤ ‖y‖} => U y) ⟨y,hy⟩

theorem Decreasing.inside (h : Decreasing U) {y : Space} (hy : ‖y‖ ≤ t) : edge U t ≤ U y :=
  iSup_le fun z => h.anti _ _ (hy.trans z.property)

theorem Decreasing.seen_le (h : Decreasing U) (t : ℝ) (z : Space) : seen U t z ≤ mass U t := by
  let A : Set Space := ball 0 t
  let B : Set Space := ball (-z) t
  have hA : MeasurableSet A := measurableSet_ball
  have hB : MeasurableSet B := measurableSet_ball
  have hv : volume (B \ A) = volume (A \ B) := by
    have he : volume B = volume A := Measure.addHaar_ball_center _ _ _
    have h₁ := measure_inter_add_sdiff (μ := volume) B hA
    have h₂ := measure_inter_add_sdiff (μ := volume) A hB
    rw [he,← h₂,inter_comm] at h₁
    exact (ENNReal.add_right_inj (measure_ne_top_of_subset inter_subset_left
      measure_ball_lt_top.ne)).mp h₁
  rw [seen_eq,mass]
  change (∫⁻ y in B, U y) ≤ ∫⁻ y in A, U y
  rw [← lintegral_inter_add_sdiff U B hA,← lintegral_inter_add_sdiff U A hB,inter_comm]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∫⁻ _ in B \ A, edge U t := setLIntegral_mono measurable_const fun y hy =>
      h.outside (not_lt.mp fun hn => hy.2 (mem_ball_zero_iff.mpr hn))
    _ = ∫⁻ _ in A \ B, edge U t := by rw [setLIntegral_const,setLIntegral_const,hv]
    _ ≤ _ := setLIntegral_mono h.measurable fun y hy => h.inside (mem_ball_zero_iff.mp hy.1).le

theorem Decreasing.positive (h : Decreasing U) (ht : 0 < t) : mass U t ≠ 0 :=
  fun he => (h.scale.pos ht).ne' (by simp only [he,ENNReal.toReal_zero])

theorem Decreasing.grow (h : Decreasing U) (ht : 0 < t) {b : ℝ} (hb : 1 ≤ b) :
    mass U (b*t) ≤ ENNReal.ofReal (b^2) * mass U t := by
  rw [← ENNReal.ofReal_toReal (h.finite (b*t)),← ENNReal.ofReal_toReal (h.finite t),
    ← ENNReal.ofReal_mul (sq_nonneg b)]
  exact ENNReal.ofReal_le_ofReal (h.scale.step ht hb)

theorem Decreasing.mono (_h : Decreasing U) (hs : s ≤ t) : mass U s ≤ mass U t :=
  lintegral_mono_set (ball_subset_ball hs)

theorem Decreasing.seen_half (h : Decreasing U) (hs : 0 < s) (hz : 3*s ≤ ‖z‖) :
    2 * seen U s z ≤ mass U s := by
  have h2 : 0 < 2*s := by positivity
  have hv : volume (ball (0:Space) (2*s)) = 8 * volume (ball (0:Space) s) := by
    rw [Measure.addHaar_ball _ _ h2.le,Measure.addHaar_ball _ _ hs.le,finrank_euclideanSpace_fin,
      ← mul_assoc,show (8:ℝ≥0∞) = ENNReal.ofReal 8 by simp,← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    ring
  have hu : seen U s z ≤ edge U (2*s) * volume (ball (0:Space) s) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun y hy => h.outside ?_
    have hy' := mem_ball_zero_iff.mp hy
    have := norm_sub_norm_le z y
    rw [norm_sub_rev z y] at this
    linarith only [hy',this,hz]
  have hl : edge U (2*s) * volume (ball (0:Space) (2*s)) ≤ mass U (2*s) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono h.measurable fun y hy => h.inside (mem_ball_zero_iff.mp hy).le
  have hg := h.grow hs one_le_two
  rw [show ENNReal.ofReal (2^2) = 4 by norm_num] at hg
  have hh : 4 * (2 * seen U s z) ≤ 4 * mass U s := by
    refine le_trans ?_ (hl.trans hg)
    rw [hv,← mul_assoc,show (4:ℝ≥0∞)*2 = 8 by norm_num,mul_left_comm]
    exact mul_le_mul_right hu _
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
