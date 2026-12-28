module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Identity
import Mathlib.Tactic

/-! The diagonal derivative term costs at most the square of the number of sites. -/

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

theorem diagonal_point (B : Finset X) (i : X) (σ : X → Spin N) :
    diagonal β p h D B i σ ^ 2 ≤
      (C σ i ^ 4 + (∑ j, |D σ i j|) ^ 4) / 2 := by
  have h : |derivative D B i σ| ≤ ∑ j, |D σ i j| :=
    (abs_sum_le_sum_abs _ B).trans (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 4
  rw [Even.pow_abs (by decide : Even 4)] at h'
  rw [H.diagonal_eq, mul_pow]
  nlinarith only [h', sq_nonneg ((C σ i)^2 - (derivative D B i σ)^2)]

theorem diagonal_bound (B : Finset X) (i : X) :
    (∫ σ, diagonal β p h D B i σ ^ 2 ∂Ghost.law N β p h) ≤ K := by
  let μ := Ghost.law N β p h
  have hd := H.continuous_diagonal B i
  have hj : Continuous (fun σ => ∑ j, |D σ i j|) :=
    continuous_finsetSum _ fun j _ => (H.continuous_D i j).abs
  have hi : Integrable (fun σ => (∑ j, |D σ i j|) ^ 4) μ := integrable_on μ (hj.pow 4)
  refine (integral_mono (integrable_on μ (by fun_prop))
    (((H.integrable_C i).add hi).div_const 2) (H.diagonal_point B i)).trans ?_
  rw [integral_div, integral_add' (H.integrable_C i) hi]
  linarith only [H.fourth_C i, H.fourth_D i]

theorem correction_bound (B : Finset X) :
    (∫ σ, correction β p h D B σ ^ 2 ∂Ghost.law N β p h) ≤ K * B.card^2 := by
  let μ := Ghost.law N β p h
  have hi (i : X) (_ : i ∈ B) :
      Integrable (fun σ => diagonal β p h D B i σ ^ 2) μ :=
    integrable_on μ ((H.continuous_diagonal B i).pow 2)
  have hc := H.continuous_correction B
  refine (integral_mono (integrable_on μ (hc.pow 2))
    ((integrable_finsetSum B hi).const_mul (B.card : ℝ))
    (fun σ => sq_sum_le_card_mul_sum_sq (s := B) (f := fun i => diagonal β p h D B i σ))).trans ?_
  rw [integral_const_mul, integral_finsetSum B hi]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => H.diagonal_bound B i)
    (Nat.cast_nonneg B.card)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  ring

theorem bound_by_boundary (hc : c ≠ 0) (B : Finset X) :
    (∫ σ, block β p h f B σ ^ 4 ∂Ghost.law N β p h) ≤
      128 * ((∫ σ, torque c B σ ^ 4 ∂Ghost.law N β p h) +
        (∫ σ, boundary β p h c B σ ^ 4 ∂Ghost.law N β p h)) + 18 * (K * B.card^2) :=
  (fourth_parts (H.continuous_block B) (continuous_torque c B) (continuous_boundary c B)
    (H.continuous_correction B) (H.identity hc B)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (H.correction_bound B) (by norm_num)))

end Input

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
