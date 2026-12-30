module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The auxiliary chord cutoff can be taken identically zero on
a neighborhood of coincidence. Its difference from the smooth cap
is small uniformly in the smoothing at the opposite pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

def outside (ε : ℝ) (z : Point 2) := smoothTransition (chord 0 z / ε - 1)

def separated (F : PairField) (d s ρ ε : ℝ) :=
  s ^ (3 / 2 : ℝ) * ∫ z, outside ε z * exchanged F d (s ^ (-(d / 2))) ρ z

theorem outside_mem (ε : ℝ) (z : Point 2) : outside ε z ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem outside_measurable (ε : ℝ) : Measurable (outside ε) :=
  smoothTransition.continuous.measurable.comp (((measurable_pole 0).div_const ε).sub_const 1)

theorem outside_zero {ε : ℝ} {z : Point 2} (hε : 0 < ε) (h : chord 0 z ≤ ε) :
    outside ε z = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hε).mpr h))

private theorem lost_limit {f : Point 2 → ℝ} (hi : Integrable f) :
    Tendsto (fun ε => ∫ z, |outside ε z - (1 - cap ε 0 z)| * ‖f z‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  conv_rhs => rw [← integral_zero (Point 2) ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖)
    (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => ?_) hi.norm ?_
  · exact (((outside_measurable ε).sub
      (measurable_const.sub (smooth_cap ε 0).continuous.measurable)).abs).aestronglyMeasurable.mul
        hi.norm.aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    obtain ⟨h₁, h₂⟩ := outside_mem ε z
    obtain ⟨h₃, h₄⟩ := cap_mem ε 0 z
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
      ⟨by linarith only [h₁, h₃], by linarith only [h₂, h₄]⟩)
  · filter_upwards [Measure.ae_ne volume (0 : Point 2)] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos (chord_positive hz.symm))] with ε he
    have h : 2 ≤ chord 0 z / ε := (le_div_iff₀ he.1).mpr (by linarith only [he.2])
    rw [outside, cap, smoothTransition.one_of_one_le (by linarith only [h]),
      smoothTransition.zero_of_nonpos (by linarith only [h]), sub_zero, sub_self, abs_zero, zero_mul]

variable {F : PairField} {D : ℝ → Point 2 → ℝ} {d T U s ρ : ℝ}

theorem exchange_bound (hr : Reflects F d) (hp : SphericalPair (constantKernel F) D d U)
    (hT : 0 < T) (hρ : 0 < ρ) :
    ∀ᵐ z ∂volume, ‖exchanged F d T ρ z‖ ≤ ‖-d * T * variation (D T) z‖ := by
  filter_upwards [Measure.ae_ne volume (0 : Point 2)] with z hz
  rw [hr.exchanged_eq hp hT hρ hz, variation, norm_mul (-d * T), norm_mul (-d * T)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_mul, norm_mul (-log _), norm_neg, Real.norm_eq_abs,
    Real.norm_of_nonneg (log_quadratic_nonneg z)]
  exact mul_le_mul_of_nonneg_right (chordLog_bound hρ z) (norm_nonneg _)

theorem exchange_integrable (hr : Reflects F d) (hp : SphericalPair (constantKernel F) D d U)
    (hT : 0 < T) (hρ : 0 < ρ)
    {g : Point 2 → ℝ} (hm : Measurable g) (hg : ∀ z, g z ∈ Icc (0 : ℝ) 1) :
    Integrable (fun z => g z * exchanged F d T ρ z) := by
  have hx : Measurable (fun z => -d * T * (chordLog ρ 0 z * D T z)) :=
    measurable_const.mul ((chordLog_smooth hρ _).continuous.measurable.mul (hp.measurable _ hT).2)
  refine ((hp.slope hT).1.const_mul (-d * T)).mono
    ((hm.mul hx).aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [Measure.ae_ne volume (0 : Point 2)] with z hz
    rw [hr.exchanged_eq hp hT hρ hz]
    rfl
  · filter_upwards [exchange_bound hr hp hT hρ] with z hz
    rw [norm_mul, Real.norm_of_nonneg (hg z).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg z).2).trans hz

theorem separated_close (hr : Reflects F d) (hp : SphericalPair (constantKernel F) D d U)
    (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ρ > 0,
      dist (separated F d s ρ ε) (cutExchange F d s ρ ε) < δ := by
  let T := s ^ (-(d / 2))
  have hT : 0 < T := rpow_pos_of_pos hs _
  have hi := (hp.slope hT).1.const_mul (-d * T)
  have hv := (lost_limit hi).const_mul (s ^ (3 / 2 : ℝ))
  rw [mul_zero] at hv
  filter_upwards [hv.eventually_lt_const hδ] with ε he ρ hρ
  have h₁ := exchange_integrable hr hp hT hρ (outside_measurable ε) (outside_mem ε)
  have h₂ := exchange_integrable hr hp hT hρ
    (show Measurable (fun z => 1 - cap ε 0 z) from
      measurable_const.sub (smooth_cap ε 0).continuous.measurable)
    (fun z => ⟨sub_nonneg.mpr (cap_mem ε 0 z).2, sub_le_self _ (cap_mem ε 0 z).1⟩)
  rw [Real.dist_eq, separated, cutExchange, ← mul_sub, abs_mul, abs_of_pos (by positivity :
    0 < s ^ (3 / 2 : ℝ)), ← integral_sub h₁ h₂]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) he
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ?_ ?_)
  · have hm : Measurable (fun z => |outside ε z - (1 - cap ε 0 z)|) :=
      ((outside_measurable ε).sub
      (measurable_const.sub (smooth_cap ε 0).continuous.measurable)).abs
    refine hi.norm.mono' (hm.aestronglyMeasurable.mul hi.norm.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    obtain ⟨ha, hb⟩ := outside_mem ε z
    obtain ⟨hc, hd⟩ := cap_mem ε 0 z
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
      ⟨by linarith only [ha, hc], by linarith only [hb, hd]⟩)
  · filter_upwards [exchange_bound hr hp hT hρ] with z hz
    rw [← sub_mul, abs_mul, ← Real.norm_eq_abs (exchanged _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
