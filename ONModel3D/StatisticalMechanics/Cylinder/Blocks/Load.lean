module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Conditional
import Mathlib.Tactic

/-! The weighted block sum, its genuine rotation derivative, and the projected derivative term. -/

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

def block (β : ℝ) (p : Site →+ X) (h : ℝ) (f : (X → Spin N) → X → ℝ)
    (B : Finset X) (σ : X → Spin N) := ∑ i ∈ B, load β p h f σ i

def derivative (D : (X → Spin N) → X → X → ℝ) (B : Finset X) (i : X)
    (σ : X → Spin N) := ∑ j ∈ B, D σ i j

def diagonal (β : ℝ) (p : Site →+ X) (h : ℝ) (D : (X → Spin N) → X → X → ℝ)
    (B : Finset X) (i : X) (σ : X → Spin N) :=
  project (Sign.action β p h) (residual β p h) σ (derivative D B i)

namespace Input

variable (H : Input β p h c f C D K)

include H

theorem continuous_load (i : X) : Continuous (fun σ => load β p h f σ i) :=
  (Sign.continuous_field i).mul (H.continuous_f i)

theorem continuous_block (B : Finset X) : Continuous (block β p h f B) :=
  continuous_finsetSum _ fun i _ => H.continuous_load i

theorem blind_block (B : Finset X) : Blind 0 (block β p h f B) := by
  intro ε σ
  unfold block load
  exact sum_congr rfl fun i _ => congrArg₂ (· * ·) (Sign.blind_field i ε σ) (H.blind_f i ε σ)

theorem continuous_derivative (B : Finset X) (i : X) : Continuous (derivative D B i) :=
  continuous_finsetSum B fun j _ => H.continuous_D i j

theorem continuous_diagonal (B : Finset X) (i : X) : Continuous (diagonal β p h D B i) :=
  Sign.continuous_expectation Sign.continuous_action
    (continuous_residual.mul (H.continuous_derivative B i))

theorem diagonal_eq (B : Finset X) (i : X) (σ : X → Spin N) :
    diagonal β p h D B i σ = C σ i * derivative D B i σ := by
  unfold diagonal derivative
  rw [project_sum B (fun j η => D η i j), mul_sum]
  exact sum_congr rfl fun j _ => H.cond σ i j

theorem changes_block (B : Finset X) (i : X) :
    LayerBridge.Capacity.Changes 0 c (Pi.single i 1) (block β p h f B)
      (derivative D B i) :=
  fun t σ => HasDerivAt.fun_sum (u := B) fun j _ => H.changes_load i j t σ

theorem changes_residual (i : X) :
    LayerBridge.Capacity.Changes 0 c (Pi.single i 1) (residual β p h)
      (fun σ => mark c i σ - Sign.axis σ i * f σ i) :=
  fun t σ => (changes_extensive c i t σ).sub (H.changes_F i t σ)

theorem integral_load (i : X) {V : (X → Spin N) → ℝ}
    (hv : Continuous V) (hb : Blind 0 V) :
    (∫ σ, Sign.axis σ i * f σ i * V σ ∂Ghost.law N β p h) =
      ∫ σ, load β p h f σ i * V σ ∂Ghost.law N β p h := by
  have hf : Continuous (fun σ => f σ i * V σ) := (H.continuous_f i).mul hv
  have hfb : Blind 0 (fun σ => f σ i * V σ) :=
    fun ε σ => congrArg₂ (· * ·) (H.blind_f i ε σ) (hb ε σ)
  have ha : Continuous (fun σ : X → Spin N => Sign.axis σ i) :=
    (continuous_apply i).comp Sign.continuous_axis
  have he := Sign.integral_expectation β p h ha hf hfb
  simpa only [← mul_assoc, Sign.expectation_axis, load, Ghost.law] using he

end Input

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
