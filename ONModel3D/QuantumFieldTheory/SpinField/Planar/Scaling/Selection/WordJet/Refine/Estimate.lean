module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The size of a mixed word with one error factor. The error is
estimated in the fourth moment; the remaining positive coefficients
need only a fixed moment and the baseline only subword second moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine

open Finset PowerSeries

variable {Ω I : Type*} {s : Finset Ω} {u : Finset I} {k : ℕ}
    {q A : Ω → ℝ} {f : Ω → I → Direction} {B W δ : ℝ}

theorem inserted {A : ℝ} (hA : 1 ≤ A) (D : Direction) (g : I → Direction)
    (hp : ∀ i ∈ u, ∑ d ∈ range k, |coeff (d+1) (g i)| ≤ A) :
    |coeff k (D * ∏ i ∈ u, g i)| ≤
      testNorm k 1 D * A^k * ∏ i ∈ u, (|coeff 0 (g i)| + 1) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    testNorm, radius_eq, sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  simp only [abs_mul, realNorm_eq, abs_one, one_pow, mul_one, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h := coeff_product (N := realNorm) (by simp) u g
    (fun i => |coeff 0 (g i)|) hA (fun _ _ => (realNorm_eq _).le)
    (m := k) (fun i hi => by simpa only [realNorm_eq] using hp i hi) (Nat.sub_le k j)
  rw [realNorm_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (Nat.sub_le _ _))
    (prod_nonneg fun _ _ => add_nonneg (abs_nonneg _) zero_le_one))

/-- One integrated coefficient in a word of forecasts. -/
def value (s : Finset Ω) (q : Ω → ℝ) (k : ℕ) (D : Ω → Direction)
    (u : Finset I) (f : Ω → I → Direction) : ℝ :=
  ∑ x ∈ s, q x * coeff k (D x * ∏ i ∈ u, f x i)

/-- Size hypotheses on the ordinary legs. The distinguished factor
will be the density, a discrepancy, or an exterior conditional error. -/
structure Control (s : Finset Ω) (q : Ω → ℝ) (k : ℕ) (u : Finset I)
    (f : Ω → I → Direction) (A : Ω → ℝ) (B W : ℝ) : Prop where
  nonneg : ∀ x ∈ s, 0 ≤ q x
  base : 1 ≤ B
  cost : 0 ≤ W
  subword : Subword s q u (fun x i => |coeff 0 (f x i)|) B
  one : ∀ x ∈ s, 1 ≤ A x
  positive : ∀ x ∈ s, ∀ i ∈ u, ∑ d ∈ range k, |coeff (d+1) (f x i)| ≤ A x
  moment : ∑ x ∈ s, q x * A x ^ (4*k) ≤ W^4

theorem Control.restrict (h : Control s q k u f A B W) {v : Finset I} (hv : v ⊆ u) :
    Control s q k v f A B W :=
  ⟨h.nonneg, h.base, h.cost, fun w hw => h.subword w (hw.trans hv), h.one,
    fun x hx i hi => h.positive x hx i (hv hi), h.moment⟩

theorem Control.bound (h : Control s q k u f A B W)
    (D : Ω → Direction) (hd : 0 ≤ δ)
    (he : ∑ x ∈ s, q x * testNorm k 1 (D x) ^ 4 ≤ δ^4) :
    |value s q k D u f| ≤ δ * W * (2*B)^u.card := by
  have h₁ : ∑ x ∈ s, q x * (testNorm k 1 (D x) ^ 2)^2 ≤ (δ^2)^2 := by
    simpa only [← pow_mul] using he
  have h₂ : ∑ x ∈ s, q x * ((A x ^ k)^2)^2 ≤ (W^2)^2 := by
    simp only [← pow_mul, show k*2*2 = 4*k by omega]
    exact h.moment
  have h₃ : ∑ x ∈ s, q x * (testNorm k 1 (D x) * A x ^ k)^2 ≤ (δ*W)^2 := by
    simp only [mul_pow]
    exact cauchy (X := fun x => testNorm k 1 (D x)^2) (Y := fun x => (A x^k)^2)
      (sq_nonneg _) (sq_nonneg _) h.nonneg h₁ h₂
  have hc := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (zero_le_one.trans h.base)
  have hb := cauchy (mul_nonneg hd h.cost) (pow_nonneg hc _) h.nonneg h₃
    (h.subword.padded h.base h.nonneg)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => ?_).trans hb)
  rw [abs_mul, abs_of_nonneg (h.nonneg x hx)]
  exact mul_le_mul_of_nonneg_left (inserted (h.one x hx) _ _ (h.positive x hx)) (h.nonneg x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine
