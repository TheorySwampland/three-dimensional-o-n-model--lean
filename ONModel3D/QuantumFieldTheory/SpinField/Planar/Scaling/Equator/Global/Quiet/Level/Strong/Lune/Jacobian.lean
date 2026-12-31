module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Curvature
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-! At fixed width the map from latitude to either signed curvature
is one-to-one and has absolute derivative at least one. Thus the
push-forward of patch area is dominated by length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune

open Set Real Filter MeasureTheory
open Loop (patch)
open Refined.Latitude (belt widths)
open scoped ENNReal

def reading (i : Bool) (z : ℝ × ℝ) := curvature i (angle z i)

theorem measurable_reading (i : Bool) : Measurable (reading i) := by
  have ha : Measurable fun z => angle z i := by
    cases i
    · exact measurable_fst.sub measurable_snd
    exact measurable_fst.add measurable_snd
  unfold reading
  simp only [curvature_eq]
  exact (measurable_const.mul (continuous_cos.measurable.comp ha)).div
    (continuous_sin.measurable.comp ha)

theorem phase (i : Bool) {z : ℝ × ℝ} (hz : z ∈ patch) :
    π/2-angle z i ∈ Ioo (-(π/2)) (π/2) := by
  have h := interval_in (angle_mem hz i)
  constructor <;> linarith only [h.1,h.2]

theorem slice_inj (i : Bool) {r : ℝ} (hr : r ∈ widths) :
    InjOn (fun θ => reading i (θ,r)) belt := by
  intro θ hθ ψ hψ h
  have hp : sign i ≠ 0 := by cases i <;> norm_num [sign]
  have ha := injOn_tan (phase i (z := (θ,r)) ⟨hθ,hr⟩) (phase i (z := (ψ,r)) ⟨hψ,hr⟩)
    (mul_left_cancel₀ hp h)
  cases i <;> simp only [angle,ite_true,Bool.false_eq_true,ite_false] at ha <;> linarith only [ha]

def rate (i : Bool) (z : ℝ × ℝ) :=
  sign i * (1/cos (π/2-angle z i)^2 * (-1))

theorem rate_lower (i : Bool) {z : ℝ × ℝ} (hz : z ∈ patch) : 1 ≤ |rate i z| := by
  have hh := phase i hz
  have hp := cos_pos_of_mem_Ioo hh
  rw [rate,abs_mul,abs_mul,show |sign i| = 1 by cases i <;> norm_num [sign],
    abs_neg,abs_one,one_mul,mul_one,abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hp)),
    le_div_iff₀ (sq_pos_of_pos hp),one_mul]
  simpa using pow_le_pow_left₀ hp.le (cos_le_one _) 2

theorem slice_deriv (i : Bool) {θ r : ℝ} (hz : (θ,r) ∈ patch) :
    HasDerivAt (fun x => reading i (x,r)) (rate i (θ,r)) θ := by
  have ha : HasDerivAt (fun x => angle (x,r) i) 1 θ := by
    cases i
    · exact (hasDerivAt_id' θ).sub_const r
    exact (hasDerivAt_id' θ).add_const r
  exact ((hasDerivAt_tan_of_mem_Ioo (phase i hz)).comp θ
    (ha.const_sub (π/2))).const_mul (sign i)

theorem slice_volume (i : Bool) {r : ℝ} (hr : r ∈ widths) {s : Set ℝ} (hs : MeasurableSet s) :
    volume.restrict belt ((fun θ => reading i (θ,r)) ⁻¹' s) ≤ volume s := by
  let f := fun θ => reading i (θ,r)
  have hf : Measurable f := (measurable_reading i).comp (measurable_id.prodMk measurable_const)
  let u := f ⁻¹' s ∩ belt
  have hu : MeasurableSet u := (hf hs).inter measurableSet_Ioo
  have hd : ∀ θ ∈ u, HasDerivWithinAt f (rate i (θ,r)) u θ :=
    fun _ h => (slice_deriv i ⟨h.2,hr⟩).hasDerivWithinAt
  rw [Measure.restrict_apply (hf hs)]
  refine le_trans ?_ (measure_mono (show f '' u ⊆ s from image_subset_iff.mpr inter_subset_left))
  have he := lintegral_image_eq_lintegral_abs_deriv_mul hu hd
    ((slice_inj i hr).mono inter_subset_right) (fun _ => 1)
  simp only [mul_one,setLIntegral_one] at he
  rw [he,← setLIntegral_one]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hu] with θ hθ
  exact ENNReal.one_le_ofReal.mpr (rate_lower i (z := (θ,r)) ⟨hθ.2,hr⟩)

theorem reading_map (i : Bool) :
    Measure.map (reading i) (volume.restrict patch) ≤ volume := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply (measurable_reading i) hs,Measure.volume_eq_prod]
  change ((volume.prod volume).restrict (belt ×ˢ widths)) _ ≤ _
  rw [← Measure.prod_restrict,Measure.prod_apply_symm ((measurable_reading i) hs)]
  have hw : volume widths ≤ 1 := by
    rw [widths,Real.volume_Ioo]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  refine le_trans (b := ∫⁻ _ in widths, volume s) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem (show MeasurableSet widths from measurableSet_Ioo)] with r hr
    exact slice_volume i hr hs
  rw [setLIntegral_const]
  exact mul_le_of_le_one_right' hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune
end
