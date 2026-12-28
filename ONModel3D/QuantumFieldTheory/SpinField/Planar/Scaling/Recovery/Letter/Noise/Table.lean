module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Variance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Rule
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring

/-! The squared variation of the actual conditional law consists
of a deterministic table estimate, a contribution controlled by
the conditional means, and a sum of single-child costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise

open Layer.Match.Draw (variation)
open UniqueCFT.Report (Law)

def linear (B J : Type) [Fintype B] [Fintype J] (L u : ℝ) :=
  16 * (Fintype.card B * L)^2 * Fintype.card J * u

def single (B I : Type) [Fintype B] [Fintype I] (L b : ℝ) :=
  144 * (Fintype.card B * L)^2 * Fintype.card I * b^4

def charge (I : Type) [Fintype I] (b : ℝ) := Fintype.card I * b^2

theorem charge_nonneg (I : Type) [Fintype I] (b : ℝ) : 0 ≤ charge I b := by
  unfold charge
  positivity

theorem linear_nonneg (B J : Type) [Fintype B] [Fintype J] (L : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ linear B J L u := by unfold linear; positivity

theorem single_nonneg (B I : Type) [Fintype B] [Fintype I] (L b : ℝ) :
    0 ≤ single B I L b := by unfold single; positivity

private theorem triple {a x y z : ℝ} (ha : 0 ≤ a) (h : a ≤ x+y+z) :
    a^2 ≤ 2*x^2 + 4*y^2 + 4*z^2 := by
  refine (pow_le_pow_left₀ ha h 2).trans ?_
  linarith only [sq_nonneg (x-y-z),sq_nonneg (y-z)]

variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq I] {T : (J → ℝ) → Law B} {b L : ℝ}
    (p q : I → Law A) (w : J → I → ℝ) (H : J → A → ℝ)

def output (T : (J → ℝ) → Law B) :=
  (Law.array p).bind fun y => T (input (column w H) y)

theorem bound (ht : ∀ a, Control (fun x => (T x).mass a) L)
    (hb : 0 ≤ b) (hw : ∀ j i, |w j i| ≤ b) (hH : ∀ j a, |H j a| ≤ 1) :
    let X := column w H
    let K := Fintype.card B * L
    variation (output p w H T) (output q w H T) ≤
      variation (T (expected p X)) (T (expected q X)) +
      K * size p X * ‖expected p X - expected q X‖ +
      6*K*b^2 * ∑ i, variation (p i) (q i) := by
  intro X K
  refine (Finset.sum_le_sum fun a _ =>
    (ht a).compare p q X (fun _ => b) (column_le w H hb hw hH)).trans_eq ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum,variation,K]
  ring

theorem square (ht : ∀ a, Control (fun x => (T x).mass a) L)
    (hb : 0 ≤ b) (hw : ∀ j i, |w j i| ≤ b) (hH : ∀ j a, |H j a| ≤ 1) :
    let X := column w H
    variation (output p w H T) (output q w H T) ^ 2 ≤
      2 * variation (T (expected p X)) (T (expected q X)) ^ 2 +
      linear B J L (charge I b) * ‖expected p X - expected q X‖ ^ 2 +
      single B I L b * ∑ i, variation (p i) (q i) ^ 2 := by
  intro X
  have hh := bound p q w H ht hb hw hH
  refine (triple (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hh).trans
    (add_le_add (add_le_add le_rfl ?_) ?_)
  · rw [mul_pow,mul_pow]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (size_sq p w H hw hH) (sq_nonneg _))
      (sq_nonneg _)) (by norm_num)).trans_eq ?_
    unfold linear charge
    ring
  have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => variation (p i) (q i))
  rw [Finset.card_univ] at hs
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
    (by norm_num)).trans_eq ?_
  unfold single
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise
end
