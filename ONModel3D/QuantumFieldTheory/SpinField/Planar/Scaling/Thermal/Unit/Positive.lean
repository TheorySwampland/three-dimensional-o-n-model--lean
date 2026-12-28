module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Recovery
import ONModel3D.StatisticalMechanics.FixedCenter.Pin
import ONModel3D.StatisticalMechanics.SingleSite

/-! The original heat bond has positive variance. Conditional on all
other sites, the spin at the origin can point opposite to its neighbour.
Its centered dot product is then strictly negative. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem heatCov_zero_pos (hν : IsFreeBoundaryState betaChi ν) : 0 < heatCov ν 0 := by
  let x : Site := Pi.single 0 1
  have hne : x ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [x] at this
  have hm : 0 ≤ readings ν (bondValue 2 (0,0)) := by
    rw [readings_bondValue (NonGaussian.Threshold.state_of_free hν).stationary]
    exact NonGaussian.Threshold.twoPoint_nonneg hν _
  let F := U ν 0 * U ν 0
  have hr (σ : SpinConfiguration 2) : 0 < resample betaChi {0} F σ := by
    let s : Spin 2 := ⟨-(σ x).val, by
      rw [Metric.mem_sphere, dist_zero_right, norm_neg, norm_eq_of_mem_sphere]⟩
    have hs : bondValue 2 (0,0) (Function.update σ 0 s) = -1 := by
      change inner ℝ (Function.update σ 0 s 0).val (Function.update σ 0 s (0 + x)).val = _
      rw [zero_add, Function.update_self, Function.update_of_ne hne]
      change inner ℝ (-(σ x).val) (σ x).val = _
      rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    have hu : U ν 0 (Function.update σ 0 s) < 0 := by
      change bondValue 2 (0,0) (Function.update σ 0 s) - readings ν (bondValue 2 (0,0)) < 0
      rw [hs]
      exact sub_neg.mpr (neg_one_lt_zero.trans_le hm)
    have := FixedCenter.patternLaw_openPos betaChi {0} fun z => (σ z).val
    rw [resample, ← integral_patternLaw]
    have hc : Continuous fun η : Pattern 2 {0} => F (fillRegion {0} σ η) :=
      F.continuous.comp (continuous_fill _ _)
    refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _)
      (fun _ => mul_self_nonneg _) (x := fun _ => s) ?_
    rw [fill_singleton]
    exact mul_ne_zero hu.ne hu.ne
  have he : heatCov ν 0 = ∫ σ, resample betaChi {0} F σ ∂ν.toMeasure := by
    rw [heatCov_eq, Nat.cast_zero, Pi.single_zero]
    change (∫ σ, F σ ∂ν.toMeasure) = _
    simpa only [integral_updateLaw] using
      integral_update_of_gibbs (NonGaussian.Threshold.state_of_free hν).gibbs {0} (F := F)
        (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [he]
  refine (integral_pos_iff_support_of_nonneg (fun σ => (hr σ).le)
    ((continuous_resample betaChi {0} F).integrable_of_hasCompactSupport (.of_compactSpace _))).mpr ?_
  rw [Function.support_eq_univ fun σ => (hr σ).ne', measure_univ]
  exact zero_lt_one

theorem heatCov_pos (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) : 0 < heatCov ν n :=
  lt_of_le_of_ne (heatCov_nonneg hν n)
    (fun h => (heatCov_zero_pos hν).ne' (heatCov_zero_of_eq_zero hν h.symm))

theorem p_pos (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) : 0 < p ν n :=
  Real.sqrt_pos.mpr (heatCov_pos hν n)

theorem T_pos (hν : IsFreeBoundaryState betaChi ν) {n : ℕ} (hn : 0 < n) : 0 < T ν n :=
  mul_pos (pow_pos (Nat.cast_pos.mpr hn) _) (p_pos hν n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit
