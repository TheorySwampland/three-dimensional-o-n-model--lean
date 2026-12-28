module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Turning total variation and a high moment in the original law into
simultaneous relative estimates. No absolute continuity or uniform
moment bound for the likelihood ratio is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Finset

variable {Ω : Type*} {s : Finset Ω} {p q E A : Ω → ℝ} {δ η r : ℝ}

/-- Charge every rejected atom to its error. An atom with zero original
mass is always rejected and charged directly in the other measure. -/
theorem trim [DecidableEq Ω] (hq : ∀ x ∈ s, 0 ≤ q x)
    (hE : ∀ x ∈ s, 0 ≤ E x) (hp : ∀ x ∈ s, p x ≤ 2 * q x + E x)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : ∑ x ∈ s, E x ≤ δ * η) :
    ∃ g ⊆ s, (∑ x ∈ s \ g, q x ≤ η) ∧ (∑ x ∈ s \ g, p x ≤ 3 * η) ∧
      ∀ x ∈ g, 0 < q x ∧ E x ≤ δ * q x := by
  let g := s.filter (fun x => 0 < q x ∧ E x ≤ δ * q x)
  have hg : g ⊆ s := filter_subset _ _
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_right ((sum_nonneg hE).trans he) hδ
  have he' : ∑ x ∈ s \ g, E x ≤ δ * η :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun x hx _ => hE x hx)).trans he
  have hq' : ∑ x ∈ s \ g, q x ≤ η := by
    apply le_of_mul_le_mul_left _ hδ
    rw [mul_sum]
    refine (sum_le_sum fun x hx => ?_).trans he'
    obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
    rcases (hq x hx).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact hE x hx
    · exact le_of_not_ge fun he => hx' (mem_filter.mpr ⟨hx, h, he⟩)
  refine ⟨g, hg, hq', ?_, fun _ hx => (mem_filter.mp hx).2⟩
  refine (sum_le_sum (fun x hx => hp x (mem_sdiff.mp hx).1)).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  linarith only [hq', he'.trans (mul_le_of_le_one_left hη hδ')]

/-- The excess of a shifted density over two can be paid with any high
moment of its deviation from the original constant coefficient. -/
theorem cover_mass {p q z a : ℝ} (hq : 0 ≤ q) (ha : |z-1| ≤ a) {d : ℕ} (hd : 0 < d) :
    p ≤ 2*q + (|p - q*z| + q*a^d) := by
  have h : z ≤ 2 + a^d := by
    have h₁ := (le_abs_self _).trans ha
    rcases le_total a 1 with h | h
    · linarith only [h₁, h, pow_nonneg ((abs_nonneg _).trans ha) d]
    · linarith only [h₁, pow_le_pow_right₀ h (show 1 ≤ d from hd), pow_one a]
  linarith only [le_abs_self (p-q*z), mul_le_mul_of_nonneg_left h hq]

/-- A finite list of error tests and a moment cutoff can be incorporated
in the same pointwise majorant. -/
theorem moment_trim [DecidableEq Ω] {d : ℕ} (hd : 0 < d) (hr : 0 < r)
    (hq : ∀ x ∈ s, 0 ≤ q x) (hA : ∀ x ∈ s, 0 ≤ A x) (hE : ∀ x ∈ s, 0 ≤ E x)
    (hp : ∀ x ∈ s, p x ≤ 2 * q x + (E x + q x * (A x / r)^d))
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : (∑ x ∈ s, E x) + (∑ x ∈ s, q x * A x ^ d) / r^d ≤ δ * η) :
    ∃ g ⊆ s, (∑ x ∈ s \ g, q x ≤ η) ∧ (∑ x ∈ s \ g, p x ≤ 3 * η) ∧
      ∀ x ∈ g, 0 < q x ∧ E x ≤ δ * q x ∧ A x ≤ r := by
  let v x := E x + q x * (A x / r)^d
  have hpw x hx := mul_nonneg (hq x hx) (pow_nonneg (div_nonneg (hA x hx) hr.le) d)
  have hv : ∑ x ∈ s, v x ≤ δ * η := by
    simpa only [v, sum_add_distrib, div_pow, div_eq_mul_inv, mul_pow, ← mul_assoc, ← sum_mul, inv_pow] using he
  obtain ⟨g, hg, hqg, hpg, h⟩ := trim hq (fun x hx => add_nonneg (hE x hx) (hpw x hx))
    hp hδ hδ' hv
  refine ⟨g, hg, hqg, hpg, fun x hx => ?_⟩
  obtain ⟨hqx, hb⟩ := h x hx
  refine ⟨hqx, (le_add_of_nonneg_right (hpw x (hg hx))).trans hb, ?_⟩
  have hc := (le_add_of_nonneg_left (hE x (hg hx))).trans hb
  have hd' : (A x / r)^d ≤ 1 := by
    apply le_of_mul_le_mul_left _ hqx
    rw [mul_one]
    exact hc.trans (mul_le_of_le_one_left hqx.le hδ')
  by_contra! hgt
  exact (one_lt_pow₀ ((one_lt_div hr).mpr hgt) hd.ne').not_ge hd'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
