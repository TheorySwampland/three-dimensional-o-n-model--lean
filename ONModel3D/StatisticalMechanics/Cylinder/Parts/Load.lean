module

public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Definition
import Mathlib.Tactic

/-! Condition the rotation equation on the visible spins. The homogeneous
field term vanishes because every residual has conditional mean zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts

open Finset MeasureTheory Conditional.Form
open FixedCenter.Large.Sign (Blind)
open LayerBridge.Capacity (Changes)
open Sign (action axis)
open Blocks (load block derivative project flux bond integrable_on)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    {β h K : ℝ} {p : Site →+ T} {c : Fin N} {d : T → T → ℝ} {w : T → ℝ}
    {f C : (T → Spin N) → T → ℝ} {D : (T → Spin N) → T → T → ℝ}

open Blocks (project_apply project_mul project_sub project_const_mul project_sum blind_coord rate)

private theorem zero_visible (σ : T → Spin N) {V : (T → Spin N) → ℝ} (hb : Blind 0 V) :
    project (action β p h) (residual d w β p h) σ V = 0 := by
  have he : project (action β p h) (residual d w β p h) σ (fun _ => 1) = 0 := by
    simp only [project_apply,mul_one,Conditional.Form.residual,Conditional.Form.F]
    rw [Blocks.expectation_sub,Blocks.expectation_blind (Sign.blind_expectation _ _),sub_self]
  simpa only [one_mul,he,zero_mul] using project_mul (H := action β p h)
    (W := residual d w β p h) (σ := σ) hb (fun _ => 1)

theorem project_rate (hc : c ≠ 0) (i : T) (σ : T → Spin N) :
    project (action β p h) (residual d w β p h) σ (rate β p h c i) =
      flux β p (A d w β p h) c i σ := by
  have hb (i j : T) : project (action β p h) (residual d w β p h) σ (bond axis c i j) =
      bond (A d w β p h) c i j σ := by
    unfold bond
    rw [project_sub,project_mul (blind_coord hc j),project_mul (blind_coord hc i)]
    rfl
  unfold rate
  rw [project_sub,project_const_mul,zero_visible _ (blind_coord hc i),mul_zero,sub_zero]
  unfold flux
  rw [project_const_mul,project_sum]
  exact congrArg (β * ·) (sum_congr rfl fun _ _ => by rw [project_sub,hb,hb])

namespace Input

variable (H : Input β p h c d w f C D K)

include H

theorem continuous_residual : Continuous (residual (N := N) d w β p h) :=
  H.continuous_U.sub (Sign.continuous_expectation Sign.continuous_action H.continuous_U)

theorem continuous_A (i : T) : Continuous fun σ : T → Spin N => A d w β p h σ i :=
  Sign.continuous_expectation Sign.continuous_action
    (H.continuous_residual.mul ((continuous_apply i).comp Sign.continuous_axis))

theorem continuous_load (i : T) : Continuous (fun σ => load β p h f σ i) :=
  (Sign.continuous_field i).mul (H.continuous_f i)

theorem continuous_block (B : Finset T) : Continuous (block β p h f B) :=
  continuous_finsetSum _ fun i _ => H.continuous_load i

theorem blind_block (B : Finset T) : Blind 0 (block β p h f B) := by
  intro ε σ
  exact sum_congr rfl fun i _ => congrArg₂ (· * ·) (Sign.blind_field i ε σ) (H.blind_f i ε σ)

theorem continuous_derivative (B : Finset T) (i : T) : Continuous (derivative D B i) :=
  continuous_finsetSum B fun j _ => H.continuous_D i j

theorem continuous_diagonal (B : Finset T) (i : T) :
    Continuous (diagonal β p h d w D B i) :=
  Sign.continuous_expectation Sign.continuous_action
    (H.continuous_residual.mul (H.continuous_derivative B i))

theorem diagonal_eq (B : Finset T) (i : T) (σ : T → Spin N) :
    diagonal β p h d w D B i σ = C σ i * derivative D B i σ := by
  unfold diagonal derivative
  rw [project_sum B (fun j η => D η i j),mul_sum]
  exact sum_congr rfl fun j _ => H.cond σ i j

theorem changes_block (B : Finset T) (i : T) :
    Changes 0 c (Pi.single i 1) (block β p h f B) (derivative D B i) :=
  fun t σ => HasDerivAt.fun_sum (u := B) fun j _ => H.changes_load i j t σ

theorem changes_residual (i : T) :
    Changes 0 c (Pi.single i 1) (residual d w β p h)
      (fun σ => G d w c i σ - axis σ i * f σ i) :=
  fun t σ => (H.changes_U i t σ).sub (H.changes_F i t σ)

theorem integral_load (i : T) {V : (T → Spin N) → ℝ} (hv : Continuous V) (hb : Blind 0 V) :
    (∫ σ, axis σ i * f σ i * V σ ∂Ghost.law N β p h) =
      ∫ σ, load β p h f σ i * V σ ∂Ghost.law N β p h := by
  have hf : Continuous (fun σ => f σ i * V σ) := (H.continuous_f i).mul hv
  have hfb : Blind 0 (fun σ => f σ i * V σ) :=
    fun ε σ => congrArg₂ (· * ·) (H.blind_f i ε σ) (hb ε σ)
  have ha : Continuous (fun σ : T → Spin N => axis σ i) :=
    (continuous_apply i).comp Sign.continuous_axis
  simpa only [← mul_assoc,Sign.expectation_axis,load,Ghost.law] using
    Sign.integral_expectation β p h ha hf hfb

theorem integral_rate (hc : c ≠ 0) (i : T) {V : (T → Spin N) → ℝ}
    (hv : Continuous V) (hb : Blind 0 V) :
    (∫ σ, residual d w β p h σ * rate β p h c i σ * V σ ∂Ghost.law N β p h) =
      ∫ σ, flux β p (A d w β p h) c i σ * V σ ∂Ghost.law N β p h := by
  simp_rw [← project_rate hc]
  exact Sign.integral_expectation _ _ _ (H.continuous_residual.mul
    (Blocks.continuous_rate c i)) hv hb

end Input

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts
end
