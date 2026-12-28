module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Harmonic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The derivative of the second harmonic in positive homogeneous field.
Integrate first on an interval away from zero, then use transverse
domination to pass the volume limit and differentiate on the lattice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open StatisticalMechanics.Susceptibility hiding boxSum
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (tilt gap continuous_action level_le_one)
open Stiffness.Slab (fieldKernel torusKernel)
open Average.Rotor (X continuous_X)
open Critical.Activation (continuous_total)
open scoped Topology

variable {h k : ℝ}

theorem state_continuous : ContinuousOn state (Set.Ioi 0) :=
  Kernel.state_continuous (by decide) betaChi_pos (ExternalField.unit 0)

theorem harmonic_continuous : ContinuousOn harmonic (Set.Ioi 0) :=
  continuousOn_const.sub (continuousOn_const.mul
    ((Kernel.continuous_pair (N := 2) 1 0).comp_continuousOn state_continuous))

theorem response_continuous (x : Site) :
    ContinuousOn (fun v => response v x) (Set.Ioi 0) := by
  have hc := ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,(continuous_second (0 : Site)).fun_mul (continuous_X x)⟩ : C(SpinConfiguration 2,ℝ))
  exact (hc.comp_continuousOn state_continuous).sub
    (harmonic_continuous.mul magnet_continuous)

theorem response_sum_continuous :
    ContinuousOn (fun v => ∑' x, response v x) (Set.Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun h hh => ?_
  have hh' : 0 < h := hh
  have hh₂ := half_pos hh'
  have hs := Kernel.summable (N := 2) (i := 0) (j := 1)
    (by decide) (by decide) betaChi_pos hh₂
  refine tendsto_tsum_of_dominated_convergence (f := response) (hs.mul_left 2)
    (fun x => (response_continuous x).continuousAt (Ioi_mem_nhds hh')) ?_
  filter_upwards [lt_mem_nhds (half_lt_self hh')] with v hv x
  obtain ⟨hp,hq,hr⟩ := row_bounds (hh₂.trans hv) x
  rw [Real.norm_eq_abs, abs_of_nonneg hp]
  exact (hq.trans hr).trans (mul_le_mul_of_nonneg_left (kernel_anti hh₂ hv.le x) zero_le_two)

private theorem continuous_periodic (L : Side) :
    Continuous (fun v => ∑ z, periodicResponse L v z) := by
  have hc (F : (Cube L → Spin 2) → ℝ) (hF : Continuous F) :
      Continuous (fun v => LeeYang.mean (tilt betaChi (project L) 0 v) F) :=
    continuous_iff_continuousAt.mpr fun v =>
      (LeeYang.mean_deriv (continuous_action betaChi (project L)) hF
        (continuous_total 0 (Cube L)) v).continuousAt
  refine continuous_finsetSum _ fun z _ => ?_
  have hs := continuous_second (0 : Cube L)
  exact (hc _ (hs.fun_mul (continuous_X z))).sub
    ((hc _ hs).mul (hc _ (continuous_X z)))

private theorem periodic_bound (L : Side) (hk : 0 < k) (hkh : k ≤ h) :
    ‖∑ z, periodicResponse L h z‖ ≤ 2 / k := by
  have hh := hk.trans_le hkh
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun z _ => periodic_nonneg hh.le z)]
  refine (Finset.sum_le_sum fun z _ =>
    (periodic_le_mixed hh.le z).trans (periodic_mixed_le h z)).trans ?_
  rw [← Finset.mul_sum]
  refine le_trans ?_ (div_le_div_of_nonneg_left zero_le_two hk hkh)
  rw [le_div_iff₀' hh, mul_left_comm, ← Kernel.torus_ward (by decide) hh]
  exact mul_le_of_le_one_right zero_le_two (level_le_one (project L) betaChi 0 h)

theorem integral_response (hk : 0 < k) (hkh : k ≤ h) :
    harmonic h - harmonic k = ∫ v in k..h, ∑' x, response v x := by
  have ht := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := atTop) (a := k) (b := h)
    (F := fun (L : Side) v => ∑ z, periodicResponse L v z)
    (f := fun v => ∑' x, response v x) (fun _ => 2 / k)
    (Eventually.of_forall fun L => (continuous_periodic L).aestronglyMeasurable)
    (Eventually.of_forall fun L => Eventually.of_forall fun v hv => periodic_bound L hk (by
      rw [Set.uIoc_of_le hkh] at hv
      exact hv.1.le)) intervalIntegrable_const
    (Eventually.of_forall fun v hv => (response_sum (show 0 < v by
      rw [Set.uIoc_of_le hkh] at hv
      exact hk.trans hv.1)).2)
  refine tendsto_nhds_unique ((harmonic_limit (hk.trans_le hkh)).sub (harmonic_limit hk))
    (ht.congr fun L => ?_)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => periodic_deriv L v)
    ((continuous_periodic L).intervalIntegrable _ _)

theorem harmonic_deriv (hh : 0 < h) : HasDerivAt harmonic (∑' x, response h x) h := by
  have hc := response_sum_continuous
  have hi : IntervalIntegrable (fun v => ∑' x, response v x) volume (h/2) h := by
    refine (hc.mono fun v hv => ?_).intervalIntegrable
    rw [Set.uIcc_of_le (half_le_self hh.le)] at hv
    exact (half_pos hh).trans_le hv.1
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioi h hh) (hc.continuousAt (Ioi_mem_nhds hh))
  refine (hd.add_const (harmonic (h/2))).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (half_lt_self hh)] with v hv
  rw [← integral_response (half_pos hh) hv.le, sub_add_cancel]

theorem log_harmonic_deriv (hh : 0 < h) :
    HasDerivAt (fun v => Real.log (harmonic v)) ((∑' x, response h x) / harmonic h) h :=
  (harmonic_deriv hh).log (harmonic_pos hh).ne'

theorem log_slope (hh : 0 < h) :
    h * deriv (fun v => Real.log (harmonic v)) h ∈ Set.Icc (0 : ℝ) 2 := by
  rw [(log_harmonic_deriv hh).deriv, ← mul_div_assoc]
  exact ⟨div_nonneg (response_bound hh).1 (harmonic_pos hh).le,
    (div_le_iff₀ (harmonic_pos hh)).mpr (response_bound hh).2⟩

theorem slope_iff (hh : 0 < h) (s : ℕ) (C : ℝ) :
    Slope s h C ↔ h * (∑' x, response h x) ≤
      C * work s h ^ (1/8 : ℝ) * harmonic h := by
  constructor
  · rintro ⟨d,hd,hle⟩
    rw [hd.unique (log_harmonic_deriv hh), ← mul_div_assoc] at hle
    exact (div_le_iff₀ (harmonic_pos hh)).mp hle
  · intro hle
    refine ⟨_,log_harmonic_deriv hh,?_⟩
    rwa [← mul_div_assoc,div_le_iff₀ (harmonic_pos hh)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
