module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Cap.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! The exchange reads the same constant-direction variation when
the chord cutoff and the antipodal smoothing are removed together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open scoped Topology

open Equator.Quiet.Sphere (chord cap smooth_cap cap_mem)
open Peak.Curvature (response)

def cutExchange (F : PairField) (d s ρ ε : ℝ) : ℝ :=
  s ^ (3 / 2 : ℝ) *
    ∫ z, (1 - cap ε 0 z) * exchanged F d (s ^ (-(d / 2))) ρ z

variable {F : PairField} {D : ℝ → Point 2 → ℝ} {d U s : ℝ}
    {ι : Type*} {l : Filter ι} {ρ ε : ι → ℝ}

private theorem cap_eventually {z : Point 2} (hz : z ≠ 0) (hε : Tendsto ε l (𝓝[>] 0)) :
    ∀ᶠ i in l, cap (ε i) 0 z = 0 := by
  have hc : 0 < chord 0 z := by
    rw [chord_origin]
    exact div_pos (pow_pos (Stress.Geometry.radius_pos hz) _)
      (add_pos_of_pos_of_nonneg one_pos (quadratic_nonneg _))
  filter_upwards [hε.eventually (Ioo_mem_nhdsGT hc)] with i hi
  rw [cap, smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((one_le_div hi.1).mpr hi.2.le))]

theorem Reflects.cutExchange_limit [l.IsCountablyGenerated]
    (h : Reflects F d) (hp : SphericalPair (constantKernel F) D d U)
    (hs : 0 < s) (hρ : Tendsto ρ l (𝓝[>] 0)) (hε : Tendsto ε l (𝓝[>] 0)) :
    Tendsto (fun i => cutExchange F d s (ρ i) (ε i)) l
      (𝓝 (response (sourceIntegral U (constantKernel F)) d s)) := by
  let T := s ^ (-(d / 2))
  have hT : 0 < T := rpow_pos_of_pos hs _
  have hpos : ∀ᶠ i in l, 0 < ρ i := hρ.eventually self_mem_nhdsWithin
  rw [hp.response_eq hs]
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖-d * T * variation (D T) z‖) ?_ ?_ (((hp.slope hT).1.const_mul _).norm) ?_)
  · filter_upwards [hpos] with i hi
    have hm : Measurable (fun z => (1 - cap (ε i) 0 z) *
        (-d * T * (chordLog (ρ i) 0 z * D T z))) :=
      (measurable_const.sub (smooth_cap _ _).continuous.measurable).mul
        (measurable_const.mul ((chordLog_smooth hi _).continuous.measurable.mul (hp.measurable _ hT).2))
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.ae_ne volume (0 : Point 2)] with z hz
    rw [h.exchanged_eq hp hT hi hz]
  · filter_upwards [hpos] with i hi
    filter_upwards [Measure.ae_ne volume (0 : Point 2)] with z hz
    rw [h.exchanged_eq hp hT hi hz, norm_mul]
    have hw := cap_mem (ε i) 0 z
    have hle : ‖1 - cap (ε i) 0 z‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hw.2)]
      exact sub_le_self _ hw.1
    refine (mul_le_of_le_one_left (norm_nonneg _) hle).trans ?_
    rw [variation, norm_mul (-d * T), norm_mul (-d * T)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_mul, norm_mul (-log _), norm_neg, Real.norm_eq_abs,
      Real.norm_of_nonneg (log_quadratic_nonneg z)]
    exact mul_le_mul_of_nonneg_right (chordLog_bound hi z) (norm_nonneg _)
  · filter_upwards [Measure.ae_ne volume (0 : Point 2)] with z hz
    have ht := (((chordLog_limit z).comp hρ).mul_const (D T z)).const_mul (-d * T)
    refine ht.congr' ?_
    filter_upwards [hpos, cap_eventually hz hε] with i hi hw
    rw [hw, sub_zero, one_mul, h.exchanged_eq hp hT hi hz]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end
