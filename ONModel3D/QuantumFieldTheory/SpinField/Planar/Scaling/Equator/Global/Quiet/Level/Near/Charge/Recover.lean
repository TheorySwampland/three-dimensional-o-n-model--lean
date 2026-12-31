module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Mean.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise identification on smooth nonnegative probes locates
the first moment on all integrable readouts, including the singular
one-sided generator. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Charge

open Critical Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Mean (Functional profile)
open scoped Topology

variable {φ : Functional} {F M : Point 2 → ℝ} {ε : ℝ}

theorem difference (hε : 0 < ε) (x : Point 2) (hM : Continuous M)
    {a : ℝ} (h : ∀ y, ‖y-x‖ ≤ ε → |M y-M x| ≤ a) :
    |(∫ y, Mean.sample hε x y * M y) - M x| ≤ a := by
  have hi : Integrable ⇑(Mean.sample hε x) :=
    (Mean.sample hε x).continuous.integrable_of_hasCompactSupport (Mean.sample_window hε x).1
  have hj : Integrable (fun y => Mean.sample hε x y * M y) :=
    ((Mean.sample hε x).continuous.mul hM).integrable_of_hasCompactSupport
      (Mean.sample_window hε x).1.mul_right
  have he : (∫ y, Mean.sample hε x y * M x) = M x := by
    rw [integral_mul_const,Mean.sample_mass,one_mul]
  conv_lhs => rhs; rhs; rw [← he]
  rw [← integral_sub hj (hi.mul_const _)]
  refine (abs_integral_le_integral_abs.trans (integral_mono (hj.sub (hi.mul_const _)).abs
    (hi.mul_const a) (fun y => ?_))).trans_eq (by rw [integral_mul_const,Mean.sample_mass,one_mul])
  rw [Pi.sub_apply,← mul_sub,abs_mul,abs_of_nonneg ((Mean.sample_window hε x).2 y)]
  by_cases hy : Mean.sample hε x y = 0
  · rw [hy,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h y (Mean.kernel_size hε hy)) ((Mean.sample_window hε x).2 y)

theorem point (hM : Continuous M) (he : ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ x,
    profile φ ε x = ∫ y, Mean.sample hε x y * M y) (x : Point 2) :
    Tendsto (fun ε => profile φ ε x) (𝓝[>] 0) (𝓝 (M x)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp (hM.continuousAt (x := x)) _ (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  rw [Real.dist_eq,he ε hε.1]
  refine (difference hε.1 x hM (a := δ/2) (fun y hy => ?_)).trans_lt (half_lt_self hδ)
  exact (h (by rw [dist_eq_norm]; exact hy.trans_lt hε.2)).le

theorem recover (hM : Continuous M) (he : ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ x,
    profile φ ε x = ∫ y, Mean.sample hε x y * M y) (hi : Integrable F) :
    Mean.eval φ F = ∫ x, F x * M x := by
  refine tendsto_nhds_unique (Mean.profile_limit φ hi)
    (tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖ * ‖φ‖)
      ?_ ?_ (hi.norm.mul_const _) (.of_forall fun x => (point hM he x).const_mul _))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (Mean.profile_integrable φ hε hi).aestronglyMeasurable
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact .of_forall fun x => by
    rw [norm_mul,Real.norm_eq_abs (profile _ _ _)]
    exact mul_le_mul_of_nonneg_left (Mean.profile_bound φ hε _) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Charge
