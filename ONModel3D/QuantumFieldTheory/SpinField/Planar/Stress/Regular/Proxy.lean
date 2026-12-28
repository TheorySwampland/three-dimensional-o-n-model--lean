module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Exponent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Full
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-!
# A regular representative for the prescribed magnetic limit

The original unit need not be continuous. Comparing it to a regular
representative of the same field law transfers the lattice estimates
to that original unit without imposing a modulus of convergence.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

open Collision

/-- Equal limits give unit ratio on the full positive-spacing filter. -/
theorem unit_ratio_of_same_limit {w : UnitFn} (hS : IsRawField S)
    (hz : HasFieldLimit atBot (law ν S z) μ)
    (hw : HasFieldLimit atBot (law ν S w) μ) (hn : IsNondegenerate μ) :
    Tendsto (fun a => (z a).val / (w a).val) atBot (𝓝 1) := by
  refine tendsto_iff_seq_tendsto.mpr fun a ha => ?_
  have hl {v : UnitFn} (hv : HasFieldLimit atBot (law ν S v) μ) :
      HasFieldLimit atTop (fun j => law ν S v (a j)) μ :=
    ⟨hv.1.comp ha, fun n f => ⟨(hv.2 n f).1, fun j => (hv.2 n f).2.1 (a j),
      (hv.2 n f).2.2.comp ha⟩⟩
  have hp := (Real.sqrt_pos.mpr (hn.2 0 plateau plateau_ne_zero)).ne'
  have hb := tendsto_probe_factor hS (hl hw) plateau
  have ht := (tendsto_probe_factor hS (hl hz) plateau).div hb hp
  rw [div_self hp] at ht
  refine ht.congr' ?_
  filter_upwards [hb.eventually_ne hp] with j hj
  exact mul_div_mul_right _ _ (mul_ne_zero_iff.mp hj).2

theorem exists_regular_proxy (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ w, Input ν S w μ Δ ∧ Tendsto (fun a => (z a).val / (w a).val) atBot (𝓝 1) := by
  have hf := h.has_full_limit plateau plateau_ne_zero
  obtain ⟨w, ρ, d, hw⟩ := exists_input hν hS hf
  have hc := FirstZero.Ball.competitor h.convergence.1 h.nondegenerate
  obtain rfl := (FirstZero.Ball.unique_exponent hw μ hc Δ).mp h.dilation
  obtain ⟨c, he⟩ := competitors_multiple hν hS plateau_ne_zero hf μ ρ hc
    (FirstZero.Ball.competing hw)
  have hi : Input ν S (adjust c w) μ Δ := he.symm ▸ hw.adjust c
  exact ⟨_, hi, unit_ratio_of_same_limit hS h.convergence hi.limit h.nondegenerate⟩

/-- Transfer the lattice estimate including the one-cell cutoff at zero. -/
theorem magnetic_lattice_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {p : ℝ} (hp : 2 * Δ < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in (atBot : Filter Spacing), ∀ x : Site,
      (z a).val ^ 2 * twoPoint ν x ≤ C * (1 + (a.val * (‖x‖ + 1)) ^ (-p)) := by
  obtain ⟨w, hw, hr⟩ := exists_regular_proxy hν hS h
  obtain ⟨C, hC, hc⟩ := hw.toRegular.lattice_bound hp
  refine ⟨2 ^ 2 * C, by positivity, ?_⟩
  filter_upwards [hc, hr.eventually_le_const one_lt_two] with a ha he x
  have hz := pow_le_pow_left₀ (z a).property.le ((div_le_iff₀ (w a).property).mp he) 2
  rw [mul_pow] at hz
  refine (mul_le_mul_of_nonneg_right hz (Threshold.twoPoint_nonneg hν x)).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha x) (by positivity)

/-- Piecewise constant magnetic kernels admit the same local majorant. -/
theorem magnetic_dominated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {p : ℝ} (hp : 2 * Δ < p) :
    Dominated ν z p := by
  obtain ⟨C, hC, hc⟩ := magnetic_lattice_bound hν hS h hp
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc] with a ha x y hxy
  rw [grid, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Threshold.twoPoint_nonneg hν _))]
  exact (ha _).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos (norm_sub_pos_iff.mpr hxy)
      (cell_gap a x y) (by linarith only [h.lower, hp]))) hC.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
