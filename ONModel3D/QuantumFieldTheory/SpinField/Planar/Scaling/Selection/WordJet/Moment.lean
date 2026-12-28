module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Product
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite record moments. A uniform second moment for every zero-degree
subword absorbs the growing number of legs. Positive coefficients are
paid for at fixed moments on their own side of the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Finset PowerSeries

variable {Ω I R : Type*} [CommRing R] {s b : Finset Ω} {u : Finset I}
    {q : Ω → ℝ} {A Z : Ω → ℝ} {C W e : ℝ} {m : ℕ}

/-- Cauchy on an arbitrary family of atoms. Weights may vanish. -/
theorem cauchy {X Y : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : ∀ x ∈ s, 0 ≤ q x)
    (hx : ∑ x ∈ s, q x * X x ^ 2 ≤ a ^ 2)
    (hy : ∑ x ∈ s, q x * Y x ^ 2 ≤ b ^ 2) :
    ∑ x ∈ s, q x * (X x * Y x) ≤ a * b := by
  apply le_of_sq_le_sq _ (mul_nonneg ha hb)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul hx hy (sum_nonneg fun x h =>
    mul_nonneg (hq x h) (sq_nonneg _)) (sq_nonneg _))
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun x h => mul_nonneg (hq x h) (sq_nonneg _))
    (fun x h => mul_nonneg (hq x h) (sq_nonneg _)) (fun _ _ => by ring_nf; exact le_rfl)

theorem first_moment (hc : 0 ≤ C) (hw : 0 ≤ W)
    (hq : ∀ x ∈ s, 0 ≤ q x) (hm : ∑ x ∈ s, q x ≤ W^2)
    (hz : ∑ x ∈ s, q x * Z x ^ 2 ≤ C^2) :
    ∑ x ∈ s, q x * Z x ≤ W * C := by
  simpa using cauchy (X := fun _ => (1:ℝ)) hw hc hq (by simpa using hm) hz

theorem restrict_square (h : b ⊆ s) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hz : ∑ x ∈ s, q x * Z x ^ 2 ≤ C) :
    ∑ x ∈ b, q x * Z x ^ 2 ≤ C :=
  (sum_le_sum_of_subset_of_nonneg h fun x hx _ => mul_nonneg (hq x hx) (sq_nonneg _)).trans hz

/-- The zero-degree estimate is used for all subwords, never for a
word of unconditioned marked numerators. -/
def Subword (s : Finset Ω) (q : Ω → ℝ) (u : Finset I) (z : Ω → I → ℝ) (C : ℝ) : Prop :=
  ∀ v ⊆ u, ∑ x ∈ s, q x * (∏ i ∈ v, z x i)^2 ≤ (C ^ v.card)^2

theorem Subword.mass {z : Ω → I → ℝ} (h : Subword s q u z C) :
    ∑ x ∈ s, q x ≤ 1 := by
  simpa using h ∅ (empty_subset u)

/-- Expanding the padded product only costs a fixed factor per leg. -/
theorem Subword.padded {z : Ω → I → ℝ} (h : Subword s q u z C)
    (hc : 1 ≤ C) (hq : ∀ x ∈ s, 0 ≤ q x) :
    ∑ x ∈ s, q x * (∏ i ∈ u, (z x i + 1))^2 ≤ ((2*C)^u.card)^2 := by
  simp only [prod_add_one]
  let t := u.powerset
  calc
    _ ≤ ∑ x ∈ s, q x * ((t.card : ℝ) * ∑ v ∈ t, (∏ i ∈ v, z x i)^2) :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (hq x hx)
    _ = (t.card : ℝ) * ∑ v ∈ t, ∑ x ∈ s, q x * (∏ i ∈ v, z x i)^2 := by
      rw [sum_comm (s := t), mul_sum]
      exact sum_congr rfl fun _ _ => by rw [← mul_sum, mul_left_comm]
    _ ≤ (t.card : ℝ) * ∑ _ ∈ t, (C ^ u.card)^2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun v hv => ?_) (by positivity)
      have hs := mem_powerset.mp hv
      exact (h v hs).trans (pow_le_pow_left₀
        (pow_nonneg (zero_le_one.trans hc) _) (pow_le_pow_right₀ hc (card_le_card hs)) _)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      simp only [t, card_powerset, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
      ring

/-- Two Cauchy inequalities retain one fourth power of the exceptional
mass. No comparison of the two laws on this event is needed. -/
theorem fourth_tail (hc : 0 ≤ C) (he : 0 ≤ e) (hw : 0 ≤ W)
    (h : b ⊆ s) (hq : ∀ x ∈ s, 0 ≤ q x) (hm : ∑ x ∈ b, q x ≤ e^4)
    (hz : ∑ x ∈ s, q x * Z x ^ 2 ≤ C^2)
    (ha : ∑ x ∈ s, q x * A x ^ (4*m) ≤ W^4) :
    ∑ x ∈ b, q x * (A x ^ m * Z x) ≤ e * W * C := by
  have hb : ∀ x ∈ b, 0 ≤ q x := fun x hx => hq x (h hx)
  refine cauchy (X := fun x => A x ^ m) (mul_nonneg he hw) hc hb ?_ (restrict_square h hq hz)
  rw [mul_pow]
  have h₁ : ∑ x ∈ b, q x ≤ (e^2)^2 := by rwa [← pow_mul]
  have h₂ : ∑ x ∈ s, q x * ((A x ^ m)^2)^2 ≤ (W^2)^2 := by
    simp only [← pow_mul, show m * 2 * 2 = 4 * m by omega]
    exact ha
  exact first_moment (sq_nonneg _) (sq_nonneg _) hb h₁ (restrict_square h hq h₂)

/-- Integrate an entire truncated word on an arbitrary exceptional set.
The last moment involves a common upper bound of the individual positive
coefficient sums. It does not involve their product. -/
theorem read_tail {N : RingSeminorm R} (hN : N 1 ≤ 1) (hc : 1 ≤ C)
    (he : 0 ≤ e) (hw : 0 ≤ W)
    (h : b ⊆ s) (hq : ∀ x ∈ s, 0 ≤ q x) (hm : ∑ x ∈ b, q x ≤ e^4)
    (f : Ω → I → PowerSeries R) (z : Ω → I → ℝ)
    (hsub : Subword s q u z C)
    (hz : ∀ x ∈ s, ∀ i ∈ u, N (coeff 0 (f x i)) ≤ z x i)
    (hA : ∀ x ∈ s, 1 ≤ A x)
    (hp : ∀ x ∈ s, ∀ i ∈ u, (∑ d ∈ range m, N (coeff (d+1) (f x i))) ≤ A x)
    (ha : ∑ x ∈ s, q x * A x ^ (4*m) ≤ W^4) :
    ∑ x ∈ b, q x * N (read m (∏ i ∈ u, f x i)) ≤
      (m+1 : ℝ) * (e * W * (2*C)^u.card) := by
  have h₁ := fourth_tail (pow_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hc)) _)
    he hw h hq hm (hsub.padded hc hq) ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hs := h hx
  rw [mul_left_comm (m+1 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (hq x hs)
  refine (map_sum_le_sum _ _ _).trans ?_
  have hpos : 0 ≤ ∏ i ∈ u, (z x i + 1) :=
    prod_nonneg fun i hi => add_nonneg ((apply_nonneg _ _).trans (hz x hs i hi)) zero_le_one
  calc
    _ ≤ ∑ _ ∈ range (m+1), A x ^ m * ∏ i ∈ u, (z x i + 1) := by
      refine sum_le_sum fun d hd => ?_
      have hd' := Nat.le_of_lt_succ (mem_range.mp hd)
      exact (coeff_product hN u (f x) (z x) (hA x hs) (hz x hs) (hp x hs) hd').trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hA x hs) hd') hpos)
    _ = _ := by simp [nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
