module

public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Load
import Mathlib.Tactic

/-! Integration by parts with any blind differentiable test. The cubic
test gives the fourth-moment identity after summing over a block. -/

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

theorem test (hc : c ≠ 0) (i : T) {V J : (T → Spin N) → ℝ}
    (hv : Continuous V) (hj : Continuous J) (hb : Blind 0 V)
    (hd : Changes 0 c (Pi.single i 1) V J) :
    (∫ σ, load β p h f σ i * V σ ∂Ghost.law N β p h) =
      (∫ σ, G d w c i σ * V σ ∂Ghost.law N β p h) +
      (∫ σ, flux β p (A d w β p h) c i σ * V σ ∂Ghost.law N β p h) +
      (∫ σ, residual d w β p h σ * J σ ∂Ghost.law N β p h) := by
  let μ := Ghost.law N β p h
  let R := residual (N := N) d w β p h
  let Y (σ : T → Spin N) := axis σ i * f σ i
  have hy : Continuous Y :=
    ((continuous_apply i).comp Sign.continuous_axis).mul (H.continuous_f i)
  have hr : Continuous R := H.continuous_residual
  have hg := H.continuous_G i
  have hc' : Changes 0 c (Pi.single i 1) (fun σ => R σ * V σ)
      (fun σ => G d w c i σ * V σ - Y σ * V σ + R σ * J σ) := by
    intro t σ
    refine ((H.changes_residual i t σ).fun_mul (hd t σ)).congr_deriv ?_
    rw [sub_mul]
  have he := Blocks.parts β p h hc i (by fun_prop) (by fun_prop) hc'
  have hx : (fun σ => R σ * V σ * Blocks.rate β p h c i σ) =
      (fun σ => R σ * Blocks.rate β p h c i σ * V σ) := funext fun _ => mul_right_comm _ _ _
  rw [hx,integral_add (integrable_on μ (by fun_prop)) (integrable_on μ (by fun_prop)),
    integral_sub (integrable_on μ (by fun_prop)) (integrable_on μ (by fun_prop))] at he
  rw [← H.integral_load i hv hb,← H.integral_rate hc i hv hb]
  change (∫ σ, Y σ * V σ ∂μ) = (∫ σ, G d w c i σ * V σ ∂μ) +
    (∫ σ, R σ * Blocks.rate β p h c i σ * V σ ∂μ) + (∫ σ, R σ * J σ ∂μ)
  linarith only [he]

theorem single (hc : c ≠ 0) (B : Finset T) (i : T) :
    (∫ σ, load β p h f σ i * (block β p h f B σ)^3 ∂Ghost.law N β p h) =
      (∫ σ, G d w c i σ * (block β p h f B σ)^3 ∂Ghost.law N β p h) +
      (∫ σ, flux β p (A d w β p h) c i σ * (block β p h f B σ)^3 ∂Ghost.law N β p h) +
      (∫ σ, diagonal β p h d w D B i σ * (3 * (block β p h f B σ)^2) ∂Ghost.law N β p h) := by
  let b := block β p h f B
  let W := fun σ => 3 * b σ^2
  let J := derivative D B i
  have hb : Continuous b := H.continuous_block B
  have hw : Continuous W := (hb.pow 2).const_mul 3
  have hj : Continuous J := H.continuous_derivative B i
  have hv : Blind 0 (fun σ => b σ ^ 3) :=
    fun ε σ => congrArg (· ^ 3) (H.blind_block B ε σ)
  have hd : Changes 0 c (Pi.single i 1) (fun σ => b σ ^ 3) (fun σ => J σ * W σ) := by
    intro t σ
    refine ((H.changes_block B i t σ).pow 3).congr_deriv ?_
    simp only [J,W,b,Nat.cast_ofNat,Nat.reduceSub]
    ring
  refine (H.test hc i (V := fun σ => b σ ^ 3) (J := fun σ => J σ * W σ)
    (hb.pow 3) (hj.mul hw) hv hd).trans ?_
  congr 1
  simp only [← mul_assoc _ (J _) (W _)]
  exact Sign.integral_expectation β p h (H.continuous_residual.mul hj) hw
    (fun ε σ => congrArg (fun x => 3 * x^2) (H.blind_block B ε σ))

theorem continuous_correction (B : Finset T) :
    Continuous (correction β p h d w D B) :=
  continuous_finsetSum _ fun i _ => H.continuous_diagonal B i

theorem continuous_boundary (B : Finset T) : Continuous (boundary β p h d w c B) :=
  continuous_finsetSum _ fun i _ => Blocks.continuous_flux H.continuous_A c i

theorem continuous_torque (B : Finset T) : Continuous (torque d w c B) :=
  continuous_finsetSum _ fun i _ => H.continuous_G i

theorem identity (hc : c ≠ 0) (B : Finset T) :
    (∫ σ, block β p h f B σ ^ 4 ∂Ghost.law N β p h) =
      ∫ σ, block β p h f B σ ^ 3 * (torque d w c B σ + boundary β p h d w c B σ) +
        3 * block β p h f B σ ^ 2 * correction β p h d w D B σ ∂Ghost.law N β p h := by
  let μ := Ghost.law N β p h
  let b := block β p h f B
  have hb : Continuous b := H.continuous_block B
  have hv : Continuous (fun σ => b σ ^ 3) := hb.pow 3
  have hw : Continuous (fun σ => 3 * b σ ^ 2) := (hb.pow 2).const_mul 3
  have he := sum_congr (s₁ := B) rfl fun i _ => H.single hc B i
  rw [sum_add_distrib,sum_add_distrib,
    Blocks.sum_integrals μ (F := fun i σ => load β p h f σ i) H.continuous_load hv,
    Blocks.sum_integrals μ H.continuous_G hv,
    Blocks.sum_integrals μ (Blocks.continuous_flux H.continuous_A c) hv,
    Blocks.sum_integrals μ (H.continuous_diagonal B) hw] at he
  change (∫ σ, b σ * b σ ^ 3 ∂μ) =
    (∫ σ, torque d w c B σ * b σ ^ 3 ∂μ) +
    (∫ σ, boundary β p h d w c B σ * b σ ^ 3 ∂μ) +
    (∫ σ, correction β p h d w D B σ * (3 * b σ ^ 2) ∂μ) at he
  have hg := H.continuous_torque B
  have hy := H.continuous_boundary B
  have hj := H.continuous_correction B
  rw [← integral_add (integrable_on μ (by fun_prop)) (integrable_on μ (by fun_prop)),
    ← integral_add (integrable_on μ (by fun_prop)) (integrable_on μ (by fun_prop))] at he
  refine Eq.trans ?_ (he.trans ?_) <;> refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  · exact pow_succ' (b σ) 3
  · unfold b
    ring

end Input

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts
end
