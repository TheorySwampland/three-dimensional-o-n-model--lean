module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison of finite terminal tables. Only on common good atoms is
a density ratio used. On the complement the two sums are estimated
separately, each in its original probability law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Finset PowerSeries

variable {Ω I R : Type*} [CommRing R] {N : RingSeminorm R}
    {s g : Finset Ω} {u : Finset I} {p q : Ω → ℝ} {m : ℕ} {C W δ e r : ℝ}
    {z : Ω → I → ℝ} {f : Ω → I → PowerSeries R} {t : Ω → I → R}

theorem common_sum (hN : N 1 ≤ 1) (hr : 1 ≤ r)
    (hδ : (r⁻¹)^(m+1) ≤ δ) (hδ' : δ ≤ 1)
    (hg : g ⊆ s) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hc : 1 ≤ C) (hsub : Subword s q u z C)
    (hz : ∀ x ∈ s, ∀ i ∈ u, 0 ≤ z x i)
    (hb : ∀ x ∈ g, ∀ i ∈ u, radius N m r (f x i) ≤ z x i + 1)
    (ht : ∀ x ∈ g, ∀ i ∈ u, N (t x i - read m (f x i)) ≤ δ) :
    ∑ x ∈ g, q x * N ((∏ i ∈ u, t x i) - read m (∏ i ∈ u, f x i)) ≤
      δ * (6*C)^u.card := by
  have hd := (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hr)) _).trans hδ
  have hc' := zero_le_one.trans hc
  have hprod : ∑ x ∈ s, q x * (∏ i ∈ u, (z x i + 1)) ≤ (2*C)^u.card := by
    simpa using first_moment (pow_nonneg (mul_nonneg (by norm_num) hc') _) zero_le_one hq
      (by simpa using hsub.mass) (hsub.padded hc hq)
  calc
    _ ≤ ∑ x ∈ g, (δ * 3^u.card) * (q x * ∏ i ∈ u, (z x i + 1)) := by
      refine sum_le_sum fun x hx => ?_
      rw [mul_left_comm, mul_assoc δ]
      refine mul_le_mul_of_nonneg_left ?_ (hq x (hg hx))
      refine (read_product hN hr hδ hδ' u (f x) (t x) _ (hb x hx) (ht x hx)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hd
      rw [← prod_const, ← prod_mul_distrib]
      refine prod_le_prod₀ ?_ ?_
      · intro i hi
        linarith only [hz x (hg hx) i hi]
      · intro i hi
        linarith only [hz x (hg hx) i hi]
    _ ≤ (δ * 3^u.card) * ∑ x ∈ s, q x * ∏ i ∈ u, (z x i + 1) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hg ?_) (by positivity)
      intro x hx _
      exact mul_nonneg (hq x hx) (prod_nonneg fun i hi => add_nonneg (hz x hx i hi) zero_le_one)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ δ * 3^u.card)).trans_eq ?_
      rw [mul_assoc, ← mul_pow, show 3 * (2*C) = 6*C by ring]

/-- Decompose the difference by events before integrating a single
absolute value. The controls on the two discarded pieces are unrelated. -/
theorem split [DecidableEq Ω] (hg : g ⊆ s) (P Q : Ω → ℝ) {a b c : ℝ}
    (h₀ : ∑ x ∈ g, |P x - Q x| ≤ a)
    (h₁ : ∑ x ∈ s \ g, |P x| ≤ b) (h₂ : ∑ x ∈ s \ g, |Q x| ≤ c) :
    |(∑ x ∈ s, P x) - ∑ x ∈ s, Q x| ≤ a + b + c := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_sdiff hg, add_comm _ (∑ x ∈ g, _), add_assoc a]
  refine add_le_add h₀ ?_
  exact (sum_le_sum fun _ _ => abs_sub _ _).trans
    (by rw [sum_add_distrib]; exact add_le_add h₁ h₂)

/-- An additive observation reads one desired coefficient of the shifted
table. The stationary side only needs its own tail estimate. -/
theorem transfer [DecidableEq Ω] {A T : Ω → ℝ} {E : ℝ}
    (hN : N 1 ≤ 1) (hr : 1 ≤ r) (hδ : (r⁻¹)^(m+1) ≤ δ) (hδ' : δ ≤ 1)
    (L : R →+ ℝ) (hL : ∀ x, |L x| ≤ N x)
    (hg : g ⊆ s) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hc : 1 ≤ C) (hsub : Subword s q u z C)
    (hz : ∀ x ∈ s, ∀ i ∈ u, N (coeff 0 (f x i)) ≤ z x i)
    (hb : ∀ x ∈ g, ∀ i ∈ u, radius N m r (f x i) ≤ z x i + 1)
    (ht : ∀ x ∈ g, ∀ i ∈ u, N (t x i - read m (f x i)) ≤ δ)
    (hchange : ∀ x ∈ g, p x * T x = q x * L (∏ i ∈ u, t x i))
    (he : 0 ≤ e) (hw : 0 ≤ W) (hbad : ∑ x ∈ s \ g, q x ≤ e^4)
    (hA : ∀ x ∈ s, 1 ≤ A x)
    (hp : ∀ x ∈ s, ∀ i ∈ u, (∑ d ∈ range m, N (coeff (d+1) (f x i))) ≤ A x)
    (ha : ∑ x ∈ s, q x * A x ^ (4*m) ≤ W^4)
    (hT : ∑ x ∈ s \ g, |p x * T x| ≤ E) :
    |(∑ x ∈ s, p x * T x) - ∑ x ∈ s, q x * L (read m (∏ i ∈ u, f x i))| ≤
      δ * (6*C)^u.card + E + (m+1 : ℝ) * (e * W * (2*C)^u.card) := by
  refine split hg _ _ ?_ hT ?_
  · refine le_trans ?_ (common_sum hN hr hδ hδ' hg hq hc hsub
      (fun x hx i hi => (apply_nonneg _ _).trans (hz x hx i hi)) hb ht)
    refine sum_le_sum fun x hx => ?_
    rw [hchange x hx, ← mul_sub, ← map_sub, abs_mul, abs_of_nonneg (hq x (hg hx))]
    exact mul_le_mul_of_nonneg_left (hL _) (hq x (hg hx))
  · refine le_trans ?_ (read_tail hN hc he hw sdiff_subset hq hbad f z hsub hz hA hp ha)
    refine sum_le_sum fun x hx => ?_
    have hx' := hq x (mem_sdiff.mp hx).1
    rw [abs_mul, abs_of_nonneg hx']
    exact mul_le_mul_of_nonneg_left (hL _) hx'

/-- For a genuine stationary law only the second moment of the complete
zero-degree word is used on discarded atoms. -/
theorem stationary_tail [DecidableEq Ω] {T : Ω → ℝ}
    (hp : ∀ x ∈ s, 0 ≤ p x) (hc : 0 ≤ C) (hm : ∑ x ∈ s \ g, p x ≤ e^4)
    (ht : ∑ x ∈ s, p x * T x ^ 2 ≤ C^2) :
    ∑ x ∈ s \ g, |p x * T x| ≤ e^2 * C := by
  have hb : ∀ x ∈ s \ g, 0 ≤ p x := fun x hx => hp x (mem_sdiff.mp hx).1
  have h₁ : ∑ x ∈ s \ g, p x ≤ (e^2)^2 := by rwa [← pow_mul]
  refine le_trans ?_ (first_moment (Z := fun x => |T x|) hc (sq_nonneg _) hb h₁ ?_)
  · exact sum_le_sum fun x hx => by rw [abs_mul, abs_of_nonneg (hb x hx)]
  · simpa only [sq_abs] using restrict_square sdiff_subset hp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
