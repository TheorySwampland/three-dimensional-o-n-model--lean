module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Fast.Fit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cost and the degree of a fixed test are independent of the angular aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Fast


open Filter Real
open Read.Mix (direction norm_direction direction_unit)
open Blend (loss loss_pos Polynomial Affine Price)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y : H} {Y Z W : H →L[ℂ] H}
    {k C A ε P : ℝ} {m n : ℕ} {f : H → ℝ}

open Refined.Transfer (weight_step weight_pos)

theorem price (h : Polynomial M Ω f P m) (a : Affine M Ω f) (hp : 0 ≤ P)
    (hA : 1 ≤ A) (hk : 1 ≤ k) :
    Price M Ω f ((P*A^m)*loss (5*k) m) (exp (-(A*(5*k)))) := by
  have h₁ : 1 ≤ 5*k := by linarith only [hk]
  have hh := h.price a hp (one_le_mul_of_one_le_of_one_le hA h₁)
  intro Y hY
  refine (hh Y hY).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [loss,loss,show 4*(A*(5*k))=A*(4*(5*k)) by ring,mul_pow,mul_add]
  exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hA))

theorem adjacent (h : Polynomial M Ω f P m) (a : Affine M Ω f) (hp : 0 ≤ P)
    (hA : 1 ≤ A) (hk : 4 ≤ k) (hy : Fit M Ω x A k Y) (hz : Fit M Ω x A (k+1) Z) :
    |f (Y Ω) - f (Z Ω)| ≤ 64*(P*A^m)*Refined.Transfer.weight m k := by
  have hi : 1 ≤ k := by linarith only [hk]
  have ht := price h a hp hA hi
  have he : 4*exp (-k) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp k,hk]
  have hd : ‖Y Ω-Z Ω‖ ≤ 4*exp (-k) := by
    have hv := norm_sub_le_norm_sub_add_norm_sub (Y Ω) x (Z Ω)
    rw [norm_sub_rev (Y Ω) x] at hv
    linarith only [hv,hy.error,hz.error,exp_le_exp.mpr (show -(k+1) ≤ -k by linarith)]
  have hl (t : ℝ) (h₁ : t ≤ exp (3*A*(k+1))) : exp (-(A*(5*k)))^2 * t ≤ 4*exp (-k) := by
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans ?_
    rw [sq,← exp_add,← exp_add]
    have hm : -(A*(5*k)) + -(A*(5*k)) + 3*A*(k+1) ≤ -k := by
      linarith only [hk,le_mul_of_one_le_left (show 0 ≤ k by linarith) hA,
        mul_le_mul_of_nonneg_left hk (zero_le_one.trans hA)]
    exact (exp_le_exp.mpr hm).trans (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
  have hu := Blend.variation a ht
    (mul_nonneg (by positivity) (loss_pos (by linarith only [hi]) m).le) (by positivity) he
    hy.remote hz.remote hy.unit hd
    (hl _ (hy.norm.trans (exp_le_exp.mpr (by linarith)))) (hl _ hz.norm)
  exact hu.trans_eq (by unfold Refined.Transfer.weight; ring)

theorem tail {V : ℕ → H →L[ℂ] H}
    (h : Polynomial M Ω f P m) (a : Affine M Ω f) (hp : 0 ≤ P)
    (hA : 1 ≤ A) (hk : 4 ≤ k) (hm : 2*(m:ℝ) ≤ k) (hv : ∀ n : ℕ, Fit M Ω x A (k+n) (V n))
    (ht : Tendsto (fun n => f (V n Ω)) atTop (𝓝 (f x))) :
    |f x - f (V 0 Ω)| ≤ 256*(P*A^m)*Refined.Transfer.weight m k := by
  have hh (n : ℕ) : |f (V n Ω)-f (V 0 Ω)| + 256*(P*A^m)*Refined.Transfer.weight m (k+n) ≤ 256*(P*A^m)*Refined.Transfer.weight m k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hl : 4 ≤ k+n := hk.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      have hi := weight_step (by linarith only [hl] : 1 ≤ k+n)
        (hm.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
      have he := hv (n+1)
      rw [Nat.cast_add,Nat.cast_one,← add_assoc k] at he ⊢
      have hz := adjacent h a hp hA hl (hv n) he
      rw [abs_sub_comm] at hz
      linarith only [ih,hz,mul_le_mul_of_nonneg_left hi (show 0 ≤ P*A^m by positivity),
        abs_sub_le (f (V (n+1) Ω)) (f (V n Ω)) (f (V 0 Ω))]
  refine le_of_tendsto (ht.sub_const (f (V 0 Ω))).abs (.of_forall fun n => ?_)
  have hw := weight_pos m (show 1 ≤ k+n by linarith only [hk,Nat.cast_nonneg (α := ℝ) n])
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 256*(P*A^m)*Refined.Transfer.weight m (k+n))).trans (hh n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Fast
end
