module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise.Single
import Mathlib.Tactic

/-! Two successive transverse contractions. Their product shrinks the
residual squared length by `1 - ρ` and allocates `ρ / 2` to each plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise

open MeasureTheory PhaseDiagram LeeYang
open QuantumFieldTheory.SpinField.Critical.Charge
open Moderate.Coupling (Distinct)
open scoped ENNReal

variable {N : ℕ+} {a b c d : Fin N}

variable {ρ : ℝ}

def first (ρ : ℝ) : ℝ := (1 - ρ) / (1 - ρ / 2)
def second (ρ : ℝ) : ℝ := 1 - ρ / 2

theorem second_mem (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) : second ρ ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  unfold second
  constructor <;> linarith

theorem first_mem (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) : first ρ ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  have hp : 0 < 1 - ρ / 2 := by linarith
  exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_lt_iff₀ hp).mpr (by linarith)⟩

theorem second_mul_first (hρ' : ρ ≤ 1 / 2) : second ρ * first ρ = 1 - ρ :=
  mul_div_cancel₀ _ (by linarith : 1 - ρ / 2 ≠ 0)

/-- Lift both planar radii while retaining the two phases. Outside the
range of the comparison we take the identity. -/
def spin (hd : Distinct a b c d) (ρ : ℝ) : Spin N → Spin N :=
  if hr : 0 < ρ ∧ ρ ≤ 1 / 2 then
    stage hd.cd (second_mem hr.1 hr.2) ∘ stage hd.ab (first_mem hr.1 hr.2)
  else id

theorem measurable_spin (hd : Distinct a b c d) (ρ : ℝ) : Measurable (spin hd ρ) := by
  unfold spin
  split_ifs
  · exact (measurable_stage _ _).comp (measurable_stage _ _)
  exact measurable_id

variable (hd : Distinct a b c d) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2)

theorem spin_eq (s : Spin N) : spin hd ρ s =
    stage hd.cd (second_mem hρ hρ') (stage hd.ab (first_mem hρ hρ') s) := by
  rw [spin, dite_eq_left ⟨hρ, hρ'⟩, Function.comp_apply]

include hρ hρ'

theorem sq_first (s : Spin N) :
    ‖coord a b (spin hd ρ s)‖ ^ 2 = (1 - ρ) * ‖coord a b s‖ ^ 2 + ρ / 2 := by
  rw [spin_eq hd hρ hρ', sq_stage_other _ _ _ hd.ac hd.ad hd.bc hd.bd, sq_stage,
    mul_add, ← mul_assoc, second_mul_first hρ', mul_sub, second_mul_first hρ', second]
  ring

theorem sq_second (s : Spin N) :
    ‖coord c d (spin hd ρ s)‖ ^ 2 = (1 - ρ) * ‖coord c d s‖ ^ 2 + ρ / 2 := by
  rw [spin_eq hd hρ hρ', sq_stage, sq_stage_other _ _ _ hd.ac.symm hd.bc.symm
    hd.ad.symm hd.bd.symm, ← mul_assoc, second_mul_first hρ', second]
  ring

theorem arg_first (s : Spin N) :
    Complex.arg (coord a b (spin hd ρ s)) = Complex.arg (coord a b s) := by
  rw [spin_eq hd hρ hρ', coord_stage_other _ _ _ hd.ac hd.ad hd.bc hd.bd,
    Complex.arg_ofReal_mul (root_pos (second_mem hρ hρ')), arg_stage]

theorem arg_second (s : Spin N) :
    Complex.arg (coord c d (spin hd ρ s)) = Complex.arg (coord c d s) := by
  rw [spin_eq hd hρ hρ', arg_stage, coord_stage_other _ _ _ hd.ac.symm hd.bc.symm
    hd.ad.symm hd.bd.symm, Complex.arg_ofReal_mul (root_pos (first_mem hρ hρ'))]

theorem other (s : Spin N) {k : Fin N} (ha : k ≠ a) (hb : k ≠ b) (hc : k ≠ c) (hd' : k ≠ d) :
    (spin hd ρ s).val k = Real.sqrt (1 - ρ) * s.val k := by
  rw [spin_eq hd hρ hρ', stage_other _ _ _ hc hd', stage_other _ _ _ ha hb, ← mul_assoc,
    ← Real.sqrt_mul (le_trans (by norm_num) (second_mem hρ hρ').1), second_mul_first hρ']

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise
end
