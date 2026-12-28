module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Integral

/-! The sign projection leaves the unit-shell integral unchanged.
The strict gain beats the fourth power from the area element and the
special conformal velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux

open Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Stress.Fixed (IsBoundedObservable IsCylinderProbe IsScalarProbe Observable
  prediction internalAverage internalAverage_dependsOn dependsOn_box_mono)
open Stress.Fixed.Gap (pairing)
open Stress.Fixed.Gap.Infinity
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Classical Topology ContDiff
open Critical
open Stress (Tensor)
open Stress.Fixed (contraction)
open Stress.Fixed.Gap.Visitor (pulse unitShell compact_unitShell)
open Stress.Fixed.Shell.Visitor (physical physical_local)

variable {r L n k : ℕ} {X Y : Observable} {v : Site} {A C R M q : ℝ}
variable {Q : Point 2 → Tensor} {u : Point 2}

def Remote (Q : Point 2 → Tensor) : Prop :=
  ∃ M > (0:ℝ), ∀ᶠ R : ℝ in atTop,
    (∀ u ∈ unitShell, ContinuousAt Q (R • u)) ∧ ∀ u ∈ unitShell, Reads Q R M u

theorem continuous_wave (hr : ∀ u ∈ unitShell, ContinuousAt Q (R • u)) :
    ContinuousOn (wave Q R) unitShell := by
  have hc : Continuous (Stress.strain (pulse 2)) :=
    continuous_matrix (Stress.strain_isWindow (Stress.Fixed.Gap.Visitor.pulse_compact 2)).continuous_entry
  have hk : Continuous (fun z : Tensor × Tensor => contraction z.1 z.2) := by
    unfold contraction
    fun_prop
  intro u hu
  have hd : ContinuousAt (fun z => Q (R • z)) u :=
    (hr _ hu).comp (f := fun z : Point 2 => R • z) (by fun_prop)
  exact (hk.continuousAt.comp (hd.prodMk hc.continuousAt)).continuousWithinAt

theorem Remote.limit (h : Remote Q) (ht : Current.BoundedTwist) :
    Tendsto (fun R : ℝ => R^4 * ∫ u in unitShell, wave Q R u) atTop (𝓝 0) := by
  obtain ⟨M,hM,hh⟩ := h
  obtain ⟨q,hq,C,hC,k,n,_,hb⟩ := bound ht
  have hv := (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).const_mul
    (constant q C M * volume.real unitShell)
  rw [mul_zero] at hv
  refine squeeze_zero_norm' ?_ hv
  filter_upwards [hh,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (M*(k:ℝ))] with R hR hr hk
  have he := average_bound (continuous_wave hR.1)
    (fun u hu => (hR.2 u hu).estimate hb hM hq hC hr hk)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hr 4)]
  refine (mul_le_mul_of_nonneg_left he (pow_pos hr 4).le).trans_eq ?_
  rw [show -(q-1) = 4 + -q + -(3:ℝ) by ring,Real.rpow_add hr,
    Real.rpow_add hr,Real.rpow_ofNat]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
