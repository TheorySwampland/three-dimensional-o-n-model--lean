module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise.Spin
import Mathlib.Tactic

/-! The single-site comparison for arbitrary nonnegative measurable
readings, with a constant independent of the lift parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise

open MeasureTheory PhaseDiagram LeeYang
open QuantumFieldTheory.SpinField.Critical.Charge
open Moderate.Coupling (Distinct)
open scoped ENNReal

variable {N : ℕ+} {a b c d : Fin N}

def constant (N : ℕ+) : ℝ := ((2 : ℝ) ^ (N : ℕ)) ^ 2

theorem constant_pos (N : ℕ+) : 0 < constant N := by
  unfold constant
  positivity

theorem lintegral_spin (hd : Distinct a b c d) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2)
    {f : Spin N → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s, f (spin hd ρ s) ∂sphereLaw N) ≤
      ENNReal.ofReal (constant N) * ∫⁻ s, f s ∂sphereLaw N := by
  have hg : Measurable fun s => f (stage hd.cd (second_mem hρ hρ') s) :=
    hf.comp (measurable_stage _ _)
  simp only [spin_eq hd hρ hρ', constant, ENNReal.ofReal_pow (by positivity : 0 ≤ (2:ℝ) ^ (N:ℕ)),
    sq (ENNReal.ofReal _), mul_assoc]
  exact (lintegral_stage hd.ab (first_mem hρ hρ') hg).trans
    (mul_le_mul_right (lintegral_stage hd.cd (second_mem hρ hρ') hf) _)

theorem map_spin_le (hd : Distinct a b c d) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) :
    (sphereLaw N).map (spin hd ρ) ≤ ENNReal.ofReal (constant N) • sphereLaw N := by
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [smul_apply, smul_eq_mul, ← lintegral_indicator_one hS, ← lintegral_indicator_one hS,
    lintegral_map (measurable_one.indicator hS) (measurable_spin hd ρ)]
  exact lintegral_spin hd hρ hρ' (measurable_one.indicator hS)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise
end
