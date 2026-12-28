module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Record.Conditional
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Mean square convergence of the actual finite magnetic record means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Record

open Critical Filter MeasureTheory
open scoped Topology

variable (μ : FieldLaw 2) (b : ℕ → Cut) {Y : Field 2 → ℝ}

theorem tendsto_ae (hm : Measurable Y) (hY : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂μ.toMeasure, Tendsto (fun j => mean μ b j Y (Cell.read b j ω)) atTop
      (𝓝 ((μ.toMeasure[Y | MeasurableSpace.comap (bits b) inferInstance]) ω)) := by
  have hl := tendsto_ae_condExp (μ := μ.toMeasure) (ℱ := filtration b) Y
  rw [information] at hl
  filter_upwards [hl, ae_all_iff.mpr (fun j => conditional μ b j hm hY)] with ω h hω
  exact h.congr fun j => (hω j).symm

/-- Every bounded measurable unit-interval reading can be projected
onto the complete magnetic bit stream by finite record averages. -/
theorem tendsto (hm : Measurable Y) (hY : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun j => ∫ ω, (mean μ b j Y (Cell.read b j ω) -
      (μ.toMeasure[Y | MeasurableSpace.comap (bits b) inferInstance]) ω) ^ 2 ∂μ.toMeasure)
        atTop (𝓝 0) := by
  let Z := μ.toMeasure[Y | MeasurableSpace.comap (bits b) inferInstance]
  have hz : Measurable Z :=
    (stronglyMeasurable_condExp.mono (Cell.measurable_bits b).comap_le).measurable
  have hl := tendsto_ae μ b hm hY
  rw [← integral_zero (μ := μ.toMeasure) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun j => ?_)
    (integrable_const _) (fun j => ?_) ?_
  · exact ((((measurable_of_finite (mean μ b j Y)).comp
      (Cell.measurable_read b j)).sub hz).pow_const 2).aestronglyMeasurable
  · filter_upwards [hl] with ω hω
    have hp : Z ω ∈ Set.Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hω
      (Eventually.of_forall fun k => mean_mem μ b k hY _)
    have h := mean_mem μ b j hY (Cell.read b j ω)
    rw [norm_pow, Real.norm_eq_abs]
    refine pow_le_one₀ (abs_nonneg _) (abs_le.mpr ?_)
    change -1 ≤ _ - Z ω ∧ _ - Z ω ≤ 1
    constructor <;> linarith only [hp.1, hp.2, h.1, h.2]
  · filter_upwards [hl] with ω hω
    simpa only [Z, sub_self, zero_pow (by decide : 2 ≠ 0)] using
      (hω.sub_const (Z ω)).pow 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Record
end
