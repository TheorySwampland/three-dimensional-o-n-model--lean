module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Projection
import Mathlib.Tactic

/-! The exchange flux after conditioning uses the one-site residual covariances. The visible field term vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open FixedCenter.Large.Sign (Blind)

variable {N : ℕ+} {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    {β h : ℝ} {p : Site →+ X} {c : Fin N}

theorem continuous_residual : Continuous (residual (N := N) β p h) :=
  (Radial.continuous_extensive N X).sub
    (Sign.continuous_expectation Sign.continuous_action (Radial.continuous_extensive N X))

theorem continuous_cov (i : X) : Continuous (fun σ : X → Spin N => cov β p h σ i) :=
  Sign.continuous_expectation Sign.continuous_action
    (continuous_residual.mul ((continuous_apply i).comp Sign.continuous_axis))

omit [AddCommGroup X] [Fintype X] [DecidableEq X] in
theorem blind_coord (hc : c ≠ 0) (i : X) : Blind 0 (fun σ => (σ i).val c) :=
  fun ε σ => FixedCenter.Large.Sign.flip_other ε σ i hc

theorem project_bond (hc : c ≠ 0) (i j : X) (σ : X → Spin N) :
    project (Sign.action β p h) (residual β p h) σ (bond Sign.axis c i j) =
      bond (cov β p h) c i j σ := by
  unfold bond
  rw [project_sub, project_mul (blind_coord hc j), project_mul (blind_coord hc i)]
  rfl

theorem project_rate (hc : c ≠ 0) (i : X) (σ : X → Spin N) :
    project (Sign.action β p h) (residual β p h) σ (rate β p h c i) =
      flux β p (cov β p h) c i σ := by
  unfold rate
  rw [project_sub, project_const_mul, project_blind (blind_coord hc i), mul_zero, sub_zero]
  unfold flux
  rw [project_const_mul, project_sum]
  refine congrArg (β * ·) (sum_congr rfl fun d _ => ?_)
  rw [project_sub, project_bond hc, project_bond hc]

theorem integral_project {U V : (X → Spin N) → ℝ}
    (hu : Continuous U) (hv : Continuous V) (hb : Blind 0 V) :
    (∫ σ, residual β p h σ * U σ * V σ ∂Ghost.law N β p h) =
      ∫ σ, project (Sign.action β p h) (residual β p h) σ U * V σ ∂Ghost.law N β p h :=
  Sign.integral_expectation _ _ _ (continuous_residual.mul hu) hv hb

theorem integral_rate (hc : c ≠ 0) (i : X) {V : (X → Spin N) → ℝ}
    (hv : Continuous V) (hb : Blind 0 V) :
    (∫ σ, residual β p h σ * rate β p h c i σ * V σ ∂Ghost.law N β p h) =
      ∫ σ, flux β p (cov β p h) c i σ * V σ ∂Ghost.law N β p h := by
  rw [integral_project (continuous_rate c i) hv hb]
  simp only [project_rate hc]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
