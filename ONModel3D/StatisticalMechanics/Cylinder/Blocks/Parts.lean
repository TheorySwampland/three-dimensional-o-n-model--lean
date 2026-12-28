module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Load
import Mathlib.Tactic

/-! Integration by parts against the cube of the weighted conditional gradient on a block. -/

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

variable {K : ℝ} {f C : (X → Spin N) → X → ℝ} {D : (X → Spin N) → X → X → ℝ}

namespace Input

variable (H : Input β p h c f C D K)

include H

theorem single (hc : c ≠ 0) (B : Finset X) (i : X) :
    (∫ σ, load β p h f σ i * (block β p h f B σ)^3 ∂Ghost.law N β p h) =
      (∫ σ, mark c i σ * (block β p h f B σ)^3 ∂Ghost.law N β p h) +
      (∫ σ, flux β p (cov β p h) c i σ * (block β p h f B σ)^3 ∂Ghost.law N β p h) +
      (∫ σ, diagonal β p h D B i σ * (3 * (block β p h f B σ)^2) ∂Ghost.law N β p h) := by
  let μ := Ghost.law N β p h
  let b := block β p h f B
  let V (σ : X → Spin N) := b σ ^ 3
  let W (σ : X → Spin N) := 3 * b σ ^ 2
  let A (σ : X → Spin N) := Sign.axis σ i * f σ i
  let R := residual (N := N) β p h
  let J := derivative D B i
  have hb : Continuous b := H.continuous_block B
  have hv : Continuous V := hb.pow 3
  have hw : Continuous W := (hb.pow 2).const_mul 3
  have ha : Continuous A :=
    ((continuous_apply i).comp Sign.continuous_axis).mul (H.continuous_f i)
  have hr : Continuous R := continuous_residual
  have hj : Continuous J := H.continuous_derivative B i
  have hm := continuous_mark c i
  have hvb : Blind 0 V := fun ε σ => congrArg (· ^ 3) (H.blind_block B ε σ)
  have hwb : Blind 0 W := fun ε σ => congrArg (fun x => 3 * x ^ 2) (H.blind_block B ε σ)
  have hd : LayerBridge.Capacity.Changes 0 c (Pi.single i 1) (fun σ => R σ * V σ)
      (fun σ => mark c i σ * V σ - A σ * V σ + R σ * J σ * W σ) := by
    intro t σ
    refine ((H.changes_residual i t σ).fun_mul
      ((H.changes_block B i t σ).pow 3)).congr_deriv ?_
    simp only [A, V, W, b, R, J, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
    ring
  have he := parts β p h hc i (by fun_prop) (by fun_prop) hd
  have hx : (fun σ => R σ * V σ * rate β p h c i σ) =
      (fun σ => R σ * rate β p h c i σ * V σ) := funext fun _ => mul_right_comm _ _ _
  rw [hx, integral_add (integrable_on μ (by fun_prop)) (integrable_on μ (by fun_prop)),
    integral_sub (integrable_on μ (by fun_prop)) (integrable_on μ (by fun_prop))] at he
  change (∫ σ, mark c i σ * V σ ∂μ) - (∫ σ, Sign.axis σ i * f σ i * V σ ∂μ) +
    (∫ σ, residual β p h σ * derivative D B i σ * W σ ∂μ) =
    -(∫ σ, residual β p h σ * rate β p h c i σ * V σ ∂μ) at he
  rw [H.integral_load i hv hvb, integral_project (H.continuous_derivative B i) hw hwb,
    integral_rate hc i hv hvb] at he
  change (∫ σ, load β p h f σ i * V σ ∂μ) =
    (∫ σ, mark c i σ * V σ ∂μ) +
    (∫ σ, flux β p (cov β p h) c i σ * V σ ∂μ) +
    (∫ σ, project (Sign.action β p h) (residual β p h) σ (derivative D B i) * W σ ∂μ)
  linarith only [he]

end Input

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
