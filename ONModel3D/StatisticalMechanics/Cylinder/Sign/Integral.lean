module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Conditional
import Mathlib.Tactic

/-! Conditional expectation under the torus law with a real field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open QuantumFieldTheory.SpinField.Critical
open FixedCenter.Large.Sign (Blind integral_mul_average average_pos)
open LeeYang (prior)

variable [Fintype I] [DecidableEq I]

theorem mean_expectation {H F G : (I → Spin N) → ℝ} (hH : Continuous H) (hF : Continuous F)
    (hG : Continuous G) (hb : Blind 0 G) :
    LeeYang.mean H (fun σ => F σ * G σ) =
      LeeYang.mean H (fun σ => expectation H F σ * G σ) := by
  have hb' : Blind 0 (fun σ => expectation H F σ * G σ) := by
    intro ε σ
    simp only [blind_expectation H F ε σ, hb ε σ]
  have hC := (continuous_expectation hH hF).mul hG
  have hu : (fun σ => F σ * G σ * Real.exp (H σ)) =
      fun σ => G σ * (F σ * Real.exp (H σ)) := funext fun σ => by ring
  rw [LeeYang.mean, LeeYang.mean, hu, ← integral_mul_average (F := fun σ => F σ * Real.exp (H σ)) hb hG (hF.mul hH.rexp),
    ← integral_mul_average hb' hC hH.rexp]
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun σ => ?_))
  have hh : 0 < FixedCenter.Large.Sign.average 0 (fun y => Real.exp (H y)) σ :=
    average_pos fun _ => Real.exp_pos _
  simp only [expectation]
  field_simp

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {β h : ℝ} {p : Site →+ T}

omit [DecidableEq T] in
theorem integral_action_eq (β : ℝ) (p : Site →+ T) (h : ℝ) (F : (T → Spin N) → ℝ) :
    (∫ σ, F σ ∂(Activation.fieldLaw β p (0 : Fin N) h).toMeasure) =
      LeeYang.mean (action β p h) F := by
  rw [Activation.integral_fieldLaw, Activation.fieldFactor, integral_torusLaw, integral_torusLaw,
    div_div_div_cancel_right₀ (torusPartition_pos N β p).ne']
  have he (σ : T → Spin N) : Real.exp (h * Activation.total 0 σ) * torusWeight β p σ =
      Real.exp (action β p h σ) := by
    rw [torusWeight, ← Real.exp_add, add_comm]
    rfl
  simp only [mul_assoc, he]
  rfl

omit [DecidableEq T] in
theorem integral_action (β : ℝ) (p : Site →+ T) (h : ℝ) {F : (T → Spin N) → ℝ}
    (_hF : Continuous F) : (∫ σ, F σ ∂(Activation.fieldLaw β p (0 : Fin N) h).toMeasure) =
      LeeYang.mean (action β p h) F :=
  integral_action_eq β p h F

theorem integral_expectation (β : ℝ) (p : Site →+ T) (h : ℝ) {F G : (T → Spin N) → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hb : Blind 0 G) :
    (∫ σ, F σ * G σ ∂(Activation.fieldLaw β p (0 : Fin N) h).toMeasure) =
      ∫ σ, expectation (action β p h) F σ * G σ ∂(Activation.fieldLaw β p (0 : Fin N) h).toMeasure := by
  rw [integral_action_eq, integral_action_eq]
  exact mean_expectation continuous_action hF hG hb

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
