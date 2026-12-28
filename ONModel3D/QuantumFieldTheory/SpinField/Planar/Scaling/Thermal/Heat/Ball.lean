module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Window
public import QFTInfra.Foundation.Spacetime
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.UnitShell

/-! Unit-mass heat windows with a physical width proportional to
the observation scale. The average may be computed on one fixed
unit ball for every positive width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Ball

open Metric Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology

def unit : Set (Point 2) := closedBall 0 1

def mass : ℝ := volume.real unit

theorem positive : 0 < mass :=
  ENNReal.toReal_pos (measure_closedBall_pos volume (0 : Point 2) zero_lt_one).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne

def weight (p : Point 2) (R x : ℝ) : Point 2 → ℝ :=
  (closedBall p (R*x)).indicator (fun _ => ((R*x)^3 * mass)⁻¹)

variable {p v : Point 2} {R x c S : ℝ}

theorem rescale (p : Point 2) (hR : 0 < R) (hx : 0 < x) (ρ : Point 2 → ℝ) :
    (∫ y, weight p R x y * ρ y) =
      mass⁻¹ * ∫ v in unit, ρ (p + (R*x) • v) := by
  have ht := mul_pos hR hx
  rw [Stress.WardFlux.integral_scale_shift _ p ht,← integral_indicator
    (show MeasurableSet unit from measurableSet_closedBall),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  have he : p + (R*x) • v ∈ closedBall p (R*x) ↔ v ∈ unit := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le,
      unit,mem_closedBall,dist_zero_right]
    exact mul_le_iff_le_one_right ht
  unfold weight
  by_cases hv : v ∈ unit
  · rw [indicator_of_mem hv,indicator_of_mem (he.mpr hv),mul_inv_rev]
    field_simp
  rw [indicator_of_notMem hv,indicator_of_notMem (mt he.mp hv),zero_mul,mul_zero,mul_zero]

theorem window (p : Point 2) (hc : 0 < c) (hS : 0 < S) :
    Window volume (weight p (c*S)) p (c^3 * mass)⁻¹ S := by
  have hm := positive
  have hR := mul_pos hc hS
  refine ⟨fun x _ => ?_,fun x hx => ?_,fun x hx => ?_,fun x hx => ?_,fun U hU => ?_⟩
  · exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  · simpa only [mul_one,setIntegral_const,smul_eq_mul,show volume.real unit = mass from rfl,
      inv_mul_cancel₀ hm.ne'] using rescale p hR hx.1 (fun _ => 1)
  · have hx' := hx.1
    filter_upwards with y
    by_cases hy : y ∈ closedBall p (c*S*x)
    · rw [weight,indicator_of_mem hy]
      positivity
    rw [weight,indicator_of_notMem hy]
  · have hx' := hx.1
    filter_upwards with y
    by_cases hy : y ∈ closedBall p (c*S*x)
    · rw [weight,indicator_of_mem hy,Real.rpow_neg hS.le,Real.rpow_ofNat]
      exact le_of_eq (by field_simp)
    rw [weight,indicator_of_notMem hy,zero_mul]
    positivity
  · obtain ⟨δ,hδ,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
    have ht : Tendsto (fun x : ℝ => (c*S)*x) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (c*S)
    filter_upwards [ht.eventually_le_const hδ] with x hx
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ closedBall p (c*S*x)
    · exact Or.inr (hball (closedBall_subset_closedBall hx hy))
    exact Or.inl (indicator_of_notMem hy _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Ball
