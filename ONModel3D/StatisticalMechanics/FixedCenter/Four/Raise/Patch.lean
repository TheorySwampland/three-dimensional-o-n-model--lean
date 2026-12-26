module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise.Resample
import Mathlib.Tactic

/-! The comparison costs multiply over the set of modified original
sites, independently of the size of the entire graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise

open MeasureTheory PhaseDiagram LeeYang
open QuantumFieldTheory.SpinField.Critical.Charge
open Moderate.Coupling (Distinct)
open scoped ENNReal

variable {N : ℕ+} {a b c d : Fin N}

variable {T : Type} [DecidableEq T]

/-- Raise both planar radii on a fixed set of original sites. -/
def patch (hd : Distinct a b c d) (ρ : ℝ) (S : Finset T) (σ : T → Spin N) (i : T) :=
  if i ∈ S then spin hd ρ (σ i) else σ i

theorem measurable_patch (hd : Distinct a b c d) (ρ : ℝ) (S : Finset T) :
    Measurable (patch hd ρ S) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ S
  · simp only [patch, ite_eq_left hi]
    exact (measurable_spin hd ρ).comp (measurable_pi_apply i)
  simp only [patch, ite_eq_right hi]
  exact measurable_pi_apply i

theorem patch_insert (hd : Distinct a b c d) (ρ : ℝ) {i : T} {S : Finset T}
    (hi : i ∉ S) (σ : T → Spin N) :
    patch hd ρ (insert i S) σ = patch hd ρ S (Function.update σ i (spin hd ρ (σ i))) := by
  funext j
  by_cases hj : j = i
  · simp [hj, patch, hi]
  simp [patch, hj]

variable [Fintype T]

theorem lintegral_patch (hd : Distinct a b c d) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2)
    (S : Finset T) {f : (T → Spin N) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ σ, f (patch hd ρ S σ) ∂prior T N) ≤
      ENNReal.ofReal (constant N) ^ S.card * ∫⁻ σ, f σ ∂prior T N := by
  induction S using Finset.induction_on with
  | empty => unfold patch; simp
  | @insert i S hi ih =>
    have hg : Measurable fun σ => f (patch hd ρ S σ) := hf.comp (measurable_patch hd ρ S)
    simp only [patch_insert hd ρ hi, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (lintegral_at hd hρ hρ' i hg).trans (mul_le_mul_right ih _)

theorem map_patch_le (hd : Distinct a b c d) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2)
    (S : Finset T) :
    (prior T N).map (patch hd ρ S) ≤ ENNReal.ofReal (constant N) ^ S.card • prior T N := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [smul_apply, smul_eq_mul, ← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_map (measurable_one.indicator hA) (measurable_patch hd ρ S)]
  exact lintegral_patch hd hρ hρ' S (measurable_one.indicator hA)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise
end
