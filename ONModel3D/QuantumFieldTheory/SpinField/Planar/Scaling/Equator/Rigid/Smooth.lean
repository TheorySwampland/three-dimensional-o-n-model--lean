module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Decay
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed frequency test works on the whole compact orbit space.
Both derivative ratios divide out the probe gain. The resulting bounds
are global in the logarithmic scale variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter MeasureTheory NonGaussian Set Orbit
open Selection.Speed (spacing)
open scoped ContDiff Topology

structure SmoothWindow (w : ℝ → ℝ) : Prop where
  positive : ∀ x : ℝ, 0 < w x
  smooth : ContDiff ℝ ∞ w
  test : Decays w
  first : Decays (deriv w)
  second : Decays (deriv (deriv w))

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {η : ℝ} {w v : ℝ → ℝ}

theorem Decays.transport (hv : Decays v) (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (s : ℝ) :
    square (axialSpectrum μ) v s = gain p (spacing s) μ ^ 2 *
      square (axialSpectrum (timeAct p s μ)) v 0 := by
  have hmap : Measurable (fun x : ℝ => Real.exp s * x) := by fun_prop
  let f := fun x => v (Real.log x)
  have hm : Measurable f := hv.continuous.measurable.comp Real.measurable_log
  have he := integral_map (f := f) (μ := axialSpectrum μ) hmap.aemeasurable hm.aestronglyMeasurable
  rw [measure_timeAct hν hS hp hμ, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),
    smul_eq_mul] at he
  simp only [square, zero_add]
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  filter_upwards [((physical hν hS hp hμ).strict (hg.strict hν hS hp hμ)).2] with x hx
  simp only [f, Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp]

def quotient (w v : ℝ → ℝ) (μ : FieldLaw 2) (s : ℝ) :=
  square (axialSpectrum μ) v s / square (axialSpectrum μ) w s

namespace SmoothWindow

variable (hw : SmoothWindow w) (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)

include hw hg hν hS hp

theorem spectrum (hμ : μ ∈ clusterLaws ν S p) : Spectrum (axialSpectrum μ) w := by
  have h := physical hν hS hp hμ
  obtain ⟨hn, he⟩ := h.strict (hg.strict hν hS hp hμ)
  refine ⟨hn, he, h.damp, hw.positive, hw.smooth, hw.test.integrable hg hν hS hp hμ,
    continuous_iff_continuousAt.mpr fun s => ?_⟩
  exact (hw.test.derivative hg hν hS hp hμ (hw.smooth.differentiable (by simp))
    hw.first s).continuousAt

theorem quotient_bound (hv : Decays v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ clusterLaws ν S p, ∀ s, |quotient w v P s| ≤ C := by
  have hc : ContinuousOn (fun P => quotient w v P 0) (clusterLaws ν S p) :=
    (hv.continuous_initial hg hν hS hp).div (hw.test.continuous_initial hg hν hS hp)
      (fun P hP => ((hw.spectrum hg hν hS hp hP).square_pos 0).ne')
  obtain ⟨B, hB⟩ := (clusterLaws_compact hν hS hp).bddAbove_image hc.abs
  refine ⟨|B|, abs_nonneg _, fun P hP s => ?_⟩
  have hh : quotient w v P s = quotient w v (timeAct p s P) 0 := by
    have hn := gain_pos hp (cluster_unit hν hS hp hP).1 (spacing s)
    rw [quotient, hv.transport hg hν hS hp hP s, hw.test.transport hg hν hS hp hP s,
      mul_div_mul_left _ _ (pow_ne_zero 2 hn.ne')]
    rfl
  rw [hh]
  exact (hB (mem_image_of_mem _ (timeAct_mem hν hS hp hP s))).trans (le_abs_self _)

theorem profile_derivative (hμ : μ ∈ clusterLaws ν S p) (s : ℝ) :
    HasDerivAt (profile (axialSpectrum μ) w) (3 + quotient w (deriv w) μ s) s := by
  have hs := hw.spectrum hg hν hS hp hμ
  have hd := hw.test.derivative hg hν hS hp hμ (hw.smooth.differentiable (by simp)) hw.first s
  simpa only [mul_one, quotient] using!
    (((hasDerivAt_id' s).const_mul 3).add (hd.log (hs.square_pos s).ne'))

theorem curvature (hμ : μ ∈ clusterLaws ν S p) (s : ℝ) :
    HasDerivAt (deriv (profile (axialSpectrum μ) w))
      (quotient w (deriv (deriv w)) μ s - quotient w (deriv w) μ s ^ 2) s := by
  have hn := ((hw.spectrum hg hν hS hp hμ).square_pos s).ne'
  have hd := hw.test.derivative hg hν hS hp hμ (hw.smooth.differentiable (by simp)) hw.first s
  have hv : Differentiable ℝ (deriv w) :=
    (hw.smooth.of_le (show (1 : WithTop ℕ∞) + 1 ≤ ∞ by simp)).deriv'.differentiable one_ne_zero
  have he := hw.first.derivative hg hν hS hp hμ hv hw.second s
  rw [show deriv (profile (axialSpectrum μ) w) = fun t => 3 + quotient w (deriv w) μ t from
    funext fun t => (hw.profile_derivative hg hν hS hp hμ t).deriv]
  convert! (he.div hd hn).const_add 3 using 1
  unfold quotient
  field_simp

theorem regularity (hμ : μ ∈ clusterLaws ν S p) :
    let F := profile (axialSpectrum μ) w
    Differentiable ℝ F ∧ (∃ A : ℝ, 0 ≤ A ∧ ∀ x, |deriv F x| ≤ A) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x v, |deriv F (x + v) - deriv F x| ≤ B * |v| := by
  obtain ⟨A, ha, hA⟩ := hw.quotient_bound hg hν hS hp hw.first
  obtain ⟨B, hb, hB⟩ := hw.quotient_bound hg hν hS hp hw.second
  have hd := hw.profile_derivative hg hν hS hp hμ
  refine ⟨fun t => (hd t).differentiableAt, ⟨3 + A, by positivity, ?_⟩, B + A ^ 2,
    by positivity, ?_⟩
  · intro t
    rw [(hd t).deriv]
    exact (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_pos (by norm_num))) (hA μ hμ t))
  · intro x v
    have he := hw.curvature hg hν hS hp hμ
    have hu (t) : ‖quotient w (deriv (deriv w)) μ t - quotient w (deriv w) μ t ^ 2‖ ≤ B + A ^ 2 := by
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add (hB μ hμ t) ?_)
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hA μ hμ t) _
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ => (he t).hasDerivWithinAt) (fun t _ => hu t) (mem_univ x) (mem_univ (x + v))

end SmoothWindow
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
