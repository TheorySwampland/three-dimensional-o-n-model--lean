module

public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Boundary
public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Identity
import Mathlib.Tactic

/-! The derivative correction costs at most a constant per site in
second moment norm. The full block estimate retains the torque term.
On the whole torus only the correction survives for an invariant form. -/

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

namespace Input

variable (H : Input β p h c d w f C D K)

include H

theorem diagonal_bound (B : Finset T) (i : T) :
    (∫ σ, diagonal β p h d w D B i σ ^ 2 ∂Ghost.law N β p h) ≤ K := by
  let μ := Ghost.law N β p h
  have hd := H.continuous_diagonal B i
  have hj : Continuous (fun σ => ∑ j, |D σ i j|) :=
    continuous_finsetSum _ fun j _ => (H.continuous_D i j).abs
  have hi : Integrable (fun σ => (∑ j, |D σ i j|) ^ 4) μ := integrable_on μ (hj.pow 4)
  refine (integral_mono (integrable_on μ (hd.pow 2))
    (((H.integrable_C i).add hi).div_const 2) ?_).trans ?_
  · intro σ
    change diagonal β p h d w D B i σ ^ 2 ≤ (C σ i ^ 4 + (∑ j, |D σ i j|)^4) / 2
    have hu : |derivative D B i σ| ≤ ∑ j, |D σ i j| :=
      (abs_sum_le_sum_abs _ B).trans (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
    have hv := pow_le_pow_left₀ (abs_nonneg _) hu 4
    rw [Even.pow_abs (by decide : Even 4)] at hv
    rw [H.diagonal_eq,mul_pow]
    nlinarith only [hv,sq_nonneg ((C σ i)^2 - (derivative D B i σ)^2)]
  rw [integral_div,integral_add' (H.integrable_C i) hi]
  linarith only [H.fourth_C i,H.fourth_D i]

theorem correction_bound (B : Finset T) :
    (∫ σ, correction β p h d w D B σ ^ 2 ∂Ghost.law N β p h) ≤ K * B.card^2 := by
  let μ := Ghost.law N β p h
  have hi (i : T) (_ : i ∈ B) :
      Integrable (fun σ => diagonal β p h d w D B i σ ^ 2) μ :=
    integrable_on μ ((H.continuous_diagonal B i).pow 2)
  refine (integral_mono (integrable_on μ ((H.continuous_correction B).pow 2))
    ((integrable_finsetSum B hi).const_mul (B.card : ℝ))
    (fun σ => sq_sum_le_card_mul_sum_sq (s := B)
      (f := fun i => diagonal β p h d w D B i σ))).trans ?_
  rw [integral_const_mul,integral_finsetSum B hi]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => H.diagonal_bound B i)
    (Nat.cast_nonneg B.card)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

theorem bound_by_boundary (hc : c ≠ 0) (B : Finset T) :
    (∫ σ, block β p h f B σ ^ 4 ∂Ghost.law N β p h) ≤
      128 * ((∫ σ, torque d w c B σ ^ 4 ∂Ghost.law N β p h) +
        (∫ σ, boundary β p h d w c B σ ^ 4 ∂Ghost.law N β p h)) + 18 * (K * B.card^2) :=
  (Blocks.fourth_parts (H.continuous_block B) (H.continuous_torque B)
    (H.continuous_boundary B) (H.continuous_correction B) (H.identity hc B)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (H.correction_bound B) (by norm_num)))

theorem global (hc : c ≠ 0) (hzero : torque d w c univ = 0) :
    (∫ σ, (∑ i, Sign.field β p h σ i * f σ i) ^ 4 ∂Ghost.law N β p h) ≤
      18 * K * Fintype.card T ^ 2 := by
  have hh := H.bound_by_boundary hc univ
  rw [hzero,boundary_univ] at hh
  simpa only [Pi.zero_apply,zero_pow (by decide : (4:ℕ) ≠ 0),integral_zero,zero_add,mul_zero,
    card_univ,mul_assoc,block,load] using hh

end Input

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts
end
