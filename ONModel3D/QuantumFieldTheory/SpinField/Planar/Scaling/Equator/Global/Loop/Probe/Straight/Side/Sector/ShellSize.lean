module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Sector.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The single-site charge controls each bounded interval of radial readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion

variable {S : Finset Sweep.Site → ℝ} {M β b θ m t : ℝ}



theorem shell_log_measurable (hs : StripEntropy S M) (β b : ℝ) :
    Measurable (shellLog S (armLength 8) β b) :=
  (shellLog_measurable hs (armLength_measurable 8) β).comp
    (measurable_const.prodMk measurable_id')

theorem shell_size (hs : StripEntropy S M) (hβ : 0 < β) (hb : 0 < b) {c : ℝ} (ht : t ≤ c) :
    ‖shellLog S (armLength 8) β b t‖ ≤
      (β/4 * ((exp c)^2 * (M+M))) * volume.real (Sector.core (β/4) b) := by
  have hh : 0 ≤ β/4 := by positivity
  refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top ?_
  intro φ hφ
  have hp := Sector.core_subset hb hφ
  have hm : 0 ≤ M := (abs_nonneg _).trans (hs.site 0 ∅)
  rw [Real.norm_of_nonneg (shell_nonneg _ _ _ _ _ hp.1.le),shell,← mul_sub,
    Shoulder.isolated,capDrop,sub_sub_sub_cancel_left]
  refine mul_le_mul hp.2 (max_le (by positivity) ?_) (le_max_left _ _) hh
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_sub _ _).trans
    (add_le_add (frontDensity_abs_le hs.site _ _) (TwoSided.pressure_bound hs.site _ _))))
    (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exp_pos t).le (exp_le_exp.mpr ht) 2) (add_nonneg hm hm))

theorem shell_integrable_time (hs : StripEntropy S M) (hβ : β ∈ Ioc (0:ℝ) (1/1000000))
    (hb : b ∈ Ioc 0 (β/4)) (a c : ℝ) :
    IntegrableOn (shellLog S (armLength 8) β b) (Icc a c) :=
  Integrable.of_bound (shell_log_measurable hs β b).aestronglyMeasurable _
    ((ae_restrict_mem measurableSet_Icc).mono fun _ ht => shell_size hs hβ.1 hb.1 ht.2)

theorem shell_integrable_radius (hs : StripEntropy S M) (hβ : β ∈ Ioc (0:ℝ) (1/1000000))
    (hb : b ∈ Ioc 0 (β/4)) {N : ℝ} (hN : 0 < N) :
    IntegrableOn (fun r => shellLog S (armLength 8) β b (log r) / r)
      (Icc N (2*N)) := by
  have hm := ((shell_log_measurable hs β b).comp measurable_log).div measurable_id'
  refine Integrable.of_bound hm.aestronglyMeasurable
    ((β/4 * ((exp (log (2*N)))^2 * (M+M))) *
      volume.real (Sector.core (β/4) b) / N) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hr' := hN.trans_le hr.1
  simp only [norm_div,Real.norm_of_nonneg hr'.le]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hN hr.1).trans
    (div_le_div_of_nonneg_right (shell_size hs hβ.1 hb.1 (log_le_log hr' hr.2)) hN.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector
end
