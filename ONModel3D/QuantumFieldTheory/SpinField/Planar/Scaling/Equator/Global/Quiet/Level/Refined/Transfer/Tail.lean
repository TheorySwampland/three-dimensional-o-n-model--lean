module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transfer.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! With starting scale at least twice the polynomial degree,
exponential decay pays for the growth at every successive scale.
A telescoping majorant controls the entire tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transfer

open Filter Real
open Read.Mix (direction norm_direction direction_unit)
open Quarter (Square)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B F : VonNeumannAlgebra H} {Ω x y : H} {Y Z W : H →L[ℂ] H}
    {k C ε P : ℝ} {m n : ℕ} {f : H → ℝ}

open Blend (loss loss_pos Polynomial Affine Price)

def weight (m : ℕ) (k : ℝ) := loss (5*k) m * exp (-k)

theorem weight_pos (m : ℕ) (hk : 1 ≤ k) : 0 < weight m k :=
  mul_pos (loss_pos (by linarith only [hk] : 1 ≤ 5*k) m) (exp_pos _)

theorem weight_step (hk : 1 ≤ k) (hm : 2*(m:ℝ) ≤ k) :
    4*weight m (k+1) ≤ 3*weight m k := by
  have hp := zero_lt_one.trans_le hk
  have hl : 4*(5*(k+1)) ≤ (4*(5*k))*exp (1/k) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (1/k)) hp.le
    rw [mul_add,mul_div_cancel₀ _ hp.ne',mul_one] at h
    linarith only [h]
  have hv := pow_le_pow_left₀ (by positivity) hl m
  rw [mul_pow (4*(5*k)) (exp (1/k)),← exp_natCast_mul] at hv
  have hu : exp ((m:ℝ)*(1/k)) ≤ exp (1/2) := by
    rw [exp_le_exp,← mul_div_assoc,mul_one,div_le_iff₀ hp]
    linarith only [hm]
  have hh : loss (5*(k+1)) m ≤ loss (5*k) m * exp (1/2) := by
    rw [loss,loss,add_mul]
    exact add_le_add (hv.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
      (le_mul_of_one_le_right (by positivity) (one_le_exp (by norm_num)))
  have ht : 4*exp (1/2) * exp (-(k+1)) ≤ 3*exp (-k) := by
    have he : exp (-k) = exp (1/2)*exp (-(k+1))*exp (1/2) := by
      rw [← exp_add,← exp_add,show 1/2 + -(k+1) + 1/2 = -k by ring]
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (1/2))
      (show 0 ≤ exp (1/2)*exp (-(k+1)) by positivity),show 0 ≤ exp (1/2)*exp (-(k+1)) by positivity]
  unfold weight
  linarith only [mul_le_mul_of_nonneg_right hh (exp_pos (-(k+1))).le,
    mul_le_mul_of_nonneg_left ht (loss_pos (by linarith only [hk] : 1 ≤ 5*k) m).le]

theorem adjacent (h : Polynomial M Ω f P m) (a : Affine M Ω f) (hp : 0 ≤ P)
    (hk : 4 ≤ k) (hy : Fit M Ω x k Y) (hz : Fit M Ω x (k+1) Z) :
    |f (Y Ω) - f (Z Ω)| ≤ 64*P*weight m k := by
  have hi : 1 ≤ 5*k := by linarith only [hk]
  have ht := h.price a hp hi
  have he : 4*exp (-k) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp k,hk]
  have hd : ‖Y Ω-Z Ω‖ ≤ 4*exp (-k) := by
    have hv := norm_sub_le_norm_sub_add_norm_sub (Y Ω) x (Z Ω)
    rw [norm_sub_rev (Y Ω) x] at hv
    linarith only [hv,hy.error,hz.error,exp_le_exp.mpr (show -(k+1) ≤ -k by linarith)]
  have hl (t : ℝ) (h₁ : t ≤ exp (3*(k+1))) : exp (-(5*k))^2 * t ≤ 4*exp (-k) := by
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans ?_
    rw [sq,← exp_add,← exp_add]
    exact (exp_le_exp.mpr (by linarith only [hk] : -(5*k) + -(5*k) + 3*(k+1) ≤ -k)).trans
      (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
  have hu := Blend.variation a ht (mul_nonneg hp (loss_pos hi m).le) (by positivity) he
    hy.remote hz.remote hy.unit hd
    (hl _ (hy.norm.trans (exp_le_exp.mpr (by linarith)))) (hl _ hz.norm)
  exact hu.trans_eq (by unfold weight; ring)

theorem tail {V : ℕ → H →L[ℂ] H}
    (h : Polynomial M Ω f P m) (a : Affine M Ω f) (hp : 0 ≤ P)
    (hk : 4 ≤ k) (hm : 2*(m:ℝ) ≤ k) (hv : ∀ n : ℕ, Fit M Ω x (k+n) (V n))
    (ht : Tendsto (fun n => f (V n Ω)) atTop (𝓝 (f x))) :
    |f x - f (V 0 Ω)| ≤ 256*P*weight m k := by
  have hh (n : ℕ) : |f (V n Ω)-f (V 0 Ω)| + 256*P*weight m (k+n) ≤ 256*P*weight m k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hl : 4 ≤ k+n := hk.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      have hi := weight_step (by linarith only [hl] : 1 ≤ k+n)
        (hm.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
      have he := hv (n+1)
      rw [Nat.cast_add,Nat.cast_one,← add_assoc k] at he ⊢
      have hz := adjacent h a hp hl (hv n) he
      rw [abs_sub_comm] at hz
      linarith only [ih,hz,mul_le_mul_of_nonneg_left hi hp,
        abs_sub_le (f (V (n+1) Ω)) (f (V n Ω)) (f (V 0 Ω))]
  refine le_of_tendsto (ht.sub_const (f (V 0 Ω))).abs (.of_forall fun n => ?_)
  have hw := weight_pos m (show 1 ≤ k+n by linarith only [hk,Nat.cast_nonneg (α := ℝ) n])
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 256*P*weight m (k+n))).trans (hh n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transfer
