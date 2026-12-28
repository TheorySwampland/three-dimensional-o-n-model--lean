module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Action
import Mathlib.Tactic

/-! Conditional projection against the residual of the extensive squared mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open FixedCenter.Large.Sign (Blind average average_pos flip_other)
open Sign (action expectation)

variable {N : ℕ+} {X : Type} [Fintype X] [DecidableEq X]

def project (H W : (X → Spin N) → ℝ) (σ : X → Spin N) :
    ((X → Spin N) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := expectation H (fun η => W η * f η) σ
  map_add' f g := by
    simp only [expectation, FixedCenter.Large.Sign.average, Pi.add_apply, mul_add, add_mul, sum_add_distrib, add_div]
  map_smul' a f := by
    simp only [expectation, FixedCenter.Large.Sign.average, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_left_comm _ a, mul_assoc, ← mul_sum]
    ring

variable {H W : (X → Spin N) → ℝ} {σ : X → Spin N}

theorem project_apply (H W : (X → Spin N) → ℝ) (σ : X → Spin N) (f : (X → Spin N) → ℝ) :
    project H W σ f = expectation H (fun η => W η * f η) σ := rfl

theorem project_sum {I : Type} (B : Finset I) (f : I → (X → Spin N) → ℝ) :
    project H W σ (fun η => ∑ i ∈ B, f i η) = ∑ i ∈ B, project H W σ (f i) := by
  rw [← map_sum]
  apply congrArg
  funext η
  rw [Finset.sum_apply]

theorem project_sub (f g : (X → Spin N) → ℝ) :
    project H W σ (fun η => f η - g η) = project H W σ f - project H W σ g :=
  map_sub _ f g

theorem project_const_mul (a : ℝ) (f : (X → Spin N) → ℝ) :
    project H W σ (fun η => a * f η) = a * project H W σ f :=
  map_smul (project H W σ) a f

theorem project_mul {g : (X → Spin N) → ℝ} (hb : Blind 0 g)
    (f : (X → Spin N) → ℝ) :
    project H W σ (fun η => f η * g η) = project H W σ f * g σ := by
  simp only [project_apply, expectation, FixedCenter.Large.Sign.average, hb _ σ, ← mul_assoc, mul_right_comm
    _ (g σ) (Real.exp _), ← sum_mul]
  ring

theorem expectation_blind {F : (X → Spin N) → ℝ} (hF : Blind 0 F)
    (H : (X → Spin N) → ℝ) (σ : X → Spin N) :
    expectation H F σ = F σ := by
  have hp : 0 < FixedCenter.Large.Sign.average 0 (fun η => Real.exp (H η)) σ := average_pos fun _ => Real.exp_pos _
  rw [expectation, FixedCenter.Large.Sign.average_mul hF, mul_div_cancel_right₀ _ hp.ne']

theorem expectation_sub (H F G : (X → Spin N) → ℝ) (σ : X → Spin N) :
    expectation H (fun η => F η - G η) σ = expectation H F σ - expectation H G σ := by
  simp only [expectation, FixedCenter.Large.Sign.average, sub_mul, sum_sub_distrib, mul_sub, sub_div]

variable [AddCommGroup X] {β h : ℝ} {p : Site →+ X} {c : Fin N}

theorem project_zero (β : ℝ) (p : Site →+ X) (h : ℝ) (σ : X → Spin N) :
    project (action β p h) (residual β p h) σ (fun _ => 1) = 0 := by
  simp only [project_apply, mul_one, residual]
  rw [expectation_sub, expectation_blind (Sign.blind_expectation _ _), sub_self]

theorem project_blind {g : (X → Spin N) → ℝ} (hb : Blind 0 g) :
    project (action β p h) (residual β p h) σ g = 0 := by
  have he := project_mul (H := action β p h) (W := residual β p h) (σ := σ) hb (fun _ => 1)
  simpa only [one_mul, project_zero, zero_mul] using he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
