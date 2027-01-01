module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Division
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Preserve a small mean through each prescribed posterior
derivative. The loss in powers depends only on the degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Finset PowerSeries UniqueCFT.Report
open Chain.Scale.Report.Gain.Carrier.Balance
open Update.Fibre (weaken product power response raw division denominator moment)
open scoped Classical

variable {X I : Type} [Fintype X] {q : Law X} {f g E : X → ℝ}
    {k n j t : ℕ} {M D L a : ℝ}

theorem small_response (u : X → I) (ha : 0 < a) (ha' : a ≤ 1) (hL : 0 < L)
    (hf : Moment q (2^(n+1)*2) M f) (hs : Moment q 1 (a^(t+n+1)*M) f)
    (hE : Moment q (2^(exponent n t)*2) L E) :
    Moment q 1 (a^t*(price n*M*L^n)) (response q u n E f) := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    have hM := hf.nonneg
    have hs' (j : ℕ) (hj : j ≤ t+n+1) : Moment q 1 (a^j*M) f :=
      hs.mono (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.le ha' hj) hM)
    have he := small_raw u ha hL (two hf) (hs' (t+1) (by omega)) hE
    let P := ∑ i : Fin n, 2*price i.val
    have hP : 0 ≤ P := sum_nonneg fun _ _ =>
      mul_nonneg (by norm_num) (price_nonneg _)
    let G (i : Fin n) (x : X) := response q u i.val E f x * coeff (n-i.val) (raw q u E 1 x)
    have hi (i : Fin n) (_ : i ∈ univ) : Moment q 1 (a^t*(P*M*L^n)) (G i) := by
      have h₀ := lower hf (by omega : i.val+1 ≤ n+1)
      have h₁ := ih i.val i.isLt h₀ (hs' (t+1+i.val+1) (by omega))
        (lower hE (by unfold exponent; omega : exponent i.val (t+1) ≤ exponent n t))
      have h₂ : Moment q 2 (price i.val*M*L^i.val) (response q u i.val E f) :=
        (moment u two_pos h₀ (lower hE (by unfold exponent; omega))).mono
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (price_ge _) hM) (by positivity))
      have h₃ := denominator u (show 0 < 2^(t+1)*2 by positivity)
        (high hE (show (n-i.val)+(t+1) ≤ exponent n t by unfold exponent; omega))
      have hj : 2*price i.val ≤ P := single_le_sum (f := fun j : Fin n => 2*price j.val)
        (fun _ _ => mul_nonneg (by norm_num) (price_nonneg _)) (mem_univ i)
      refine (small_product ha (pow_pos hL _) h₂ h₁ h₃).mono ?_
      rw [mul_assoc (2:ℝ) _ (L^(n-i.val)),mul_assoc _ (L^i.val) (L^(n-i.val)),← pow_add,
        Nat.add_sub_of_le i.isLt.le]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj hM) (pow_nonneg hL.le n))
        (pow_nonneg ha.le t))
      ring
    rw [show response q u n E f = fun x => coeff n (raw q u E f x) -
      ∑ i : Fin n, G i x from funext (division q u n E f)]
    refine (he.sub (Moment.sum univ one_pos (by positivity) hi) one_pos).mono ?_
    rw [card_univ,Fintype.card_fin,price]
    unfold P
    exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
