module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Product
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In formal division the test occurs once. Keep the ordinary
moment for every lower response and spend the small first moment
on exactly one factor of each term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Finset PowerSeries UniqueCFT.Report
open Chain.Scale.Report.Gain.Carrier.Balance
open Update.Fibre (weaken product power response raw division denominator moment)
open scoped Classical

variable {X I : Type} [Fintype X] {q : Law X} {f g E : X → ℝ}
    {k n j t : ℕ} {M D L a : ℝ}

def price (n : ℕ) : ℝ :=
  2*(2 + n * ∑ i : Fin n, 2*price i.val)
termination_by n
decreasing_by exact i.isLt

theorem price_ge (n : ℕ) : Update.Fibre.price n ≤ price n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he := sum_le_sum (s := univ) (f := fun i : Fin n => Update.Fibre.price i.val)
      (g := fun i => 2*price i.val) fun i _ =>
      (ih _ i.isLt).trans (le_mul_of_one_le_left
        ((Update.Fibre.price_nonneg _).trans (ih _ i.isLt)) one_le_two)
    rw [Update.Fibre.price,price]
    exact mul_le_mul_of_nonneg_left (add_le_add one_le_two
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))) (by norm_num)

theorem price_nonneg (n : ℕ) : 0 ≤ price n :=
  (Update.Fibre.price_nonneg n).trans (price_ge n)

def exponent (n t : ℕ) := 2*n+t+4

theorem lower {x y : ℕ} (h : Moment q (2^x*2) D g) (hle : y ≤ x) :
    Moment q (2^y*2) D g := weaken h hle

theorem high {x y z : ℕ} (h : Moment q (2^x*2) D g) (hle : y+z ≤ x) :
    Moment q (2^y*(2^z*2)) D g := by
  rw [← mul_assoc,← pow_add]
  exact weaken h hle

theorem two {x : ℕ} (h : Moment q (2^x*2) D g) : Moment q 2 D g := by
  simpa only [pow_zero,one_mul] using lower h (Nat.zero_le x)

theorem small_raw (u : X → I) (ha : 0 < a) (hL : 0 < L)
    (hf : Moment q 2 M f) (hs : Moment q 1 (a^(t+1)*M) f)
    (hE : Moment q (2^(exponent n t)*2) L E) :
    Moment q 1 (a^t*(2*M*L^n)) (fun x => coeff n (raw q u E f x)) := by
  have h₀ : Moment q (2^(t+1)*2) (L^n) (fun x => E x^n) :=
    power (high hE (show n+(t+1) ≤ exponent n t by unfold exponent; omega))
  refine ((small_product ha (pow_pos hL n) hf hs h₀).post one_pos u).dom ?_
  intro x
  rw [Update.Fibre.raw_coeff,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
