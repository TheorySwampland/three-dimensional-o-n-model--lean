module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the strong distance to a common logarithmic comparison set for
each finite report, charged under the sum of the two laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter Finset
open scoped Topology

open Real

/-- Contrast of two probabilities in the equally weighted mixture.
Atoms of zero mass on both sides contribute zero to every integral. -/
def contrast (p q : ℝ) := (p - q) / (p + q)

private theorem upper_log {p q τ : ℝ} (hp : 0 < p) (hq : 0 < q) (hτ : 0 ≤ τ)
    (hs : p + q ≤ 4 * q) (hd : 4 * (p - q) ≤ τ * (p+q)) : log (p / q) ≤ τ := by
  apply (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hq]
  linarith only [hd, mul_le_mul_of_nonneg_left hs hτ]

/-- Contrast near zero forces common support and a small logarithmic
ratio, with no lower bound on individual atom masses. -/
theorem log_of_contrast {p q τ : ℝ} (hpq : 0 < p+q) (hτ : 0 ≤ τ) (hu : τ ≤ 1)
    (hd : |contrast p q| ≤ τ / 4) : 0 < p ∧ 0 < q ∧ |log (p/q)| ≤ τ := by
  rw [contrast, abs_div, abs_of_pos hpq, div_le_iff₀ hpq] at hd
  have hm := mul_le_mul_of_nonneg_right hu hpq.le
  have h₁ := (le_abs_self _).trans hd
  have h₂ := (neg_le_abs _).trans hd
  have hp : 0 < p := by linarith only [h₂, hm, hpq]
  have hq : 0 < q := by linarith only [h₁, hm, hpq]
  refine ⟨hp, hq, abs_le.mpr ⟨?_, ?_⟩⟩
  · have he := upper_log hq hp hτ (by linarith only [h₂, hm, hpq]) (by linarith only [h₂])
    rwa [← inv_div, Real.log_inv, neg_le] at he
  exact upper_log hp hq hτ (by linarith only [h₁, hm, hpq]) (by linarith only [h₁])

/-- A pair of laws on a finite common record. -/
structure Pair where
  Ω : Type
  atoms : Finset Ω
  p : Ω → ℝ
  q : Ω → ℝ
  left : ∀ x ∈ atoms, 0 ≤ p x
  right : ∀ x ∈ atoms, 0 ≤ q x

namespace Pair

variable (P : Pair) {τ : ℝ} {u : ℕ}

/-- The high mixture moment used in the strong comparison. -/
def moment (u : ℕ) := ∑ x ∈ P.atoms,
  (P.p x + P.q x) / 2 * |contrast (P.p x) (P.q x)| ^ u

/-- Bad atoms include every failure of common support. -/
def bad (τ : ℝ) := P.atoms.filter fun x =>
  ¬ (0 < P.p x ∧ 0 < P.q x ∧ |log (P.p x / P.q x)| ≤ τ)

def mass (τ : ℝ) := ∑ x ∈ P.bad τ, (P.p x + P.q x)

theorem mass_nonneg (τ : ℝ) : 0 ≤ P.mass τ := by
  apply sum_nonneg
  intro x hx
  have he := (mem_filter.mp hx).1
  exact add_nonneg (P.left x he) (P.right x he)

/-- Charge under the sum of the two laws, even on one-sided atoms. -/
theorem mass_bound (hτ : 0 ≤ τ) (hu : τ ≤ 1) (u : ℕ) :
    (τ / 4) ^ u * P.mass τ ≤ 2 * P.moment u := by
  let F (x : P.Ω) := P.p x + P.q x
  let G (x : P.Ω) := |contrast (P.p x) (P.q x)| ^ u
  have hn (x : P.Ω) (hx : x ∈ P.atoms) : 0 ≤ F x :=
    add_nonneg (P.left x hx) (P.right x hx)
  calc
    _ ≤ ∑ x ∈ P.bad τ, F x * G x := by
      rw [mass, mul_sum]
      apply sum_le_sum
      intro x hx
      obtain ⟨hx', hbad⟩ := mem_filter.mp hx
      rw [mul_comm]
      rcases (hn x hx').eq_or_lt with hs | hs
      · change F x * _ ≤ _
        rw [← hs, zero_mul, zero_mul]
      have hg : τ / 4 ≤ |contrast (P.p x) (P.q x)| :=
        le_of_not_ge fun h => hbad (log_of_contrast hs hτ hu h)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg u) hs.le
    _ ≤ ∑ x ∈ P.atoms, F x * G x := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun x hx _ => mul_nonneg (hn x hx) (pow_nonneg (abs_nonneg _) _)
    _ = _ := by
      rw [moment, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      unfold F G
      ring

end Pair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
