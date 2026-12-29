module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Hilbert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The terminal signed pairing is controlled by its reference norm and the large-contrast mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Finset Reference
open Meet (Pair contrast)
open Meet.Clipping (direct square weighted)
open Meet.Reading
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {κ d M : ℝ} {k a : ℕ}

theorem direct_le (hκ : 0 < κ) (hp : Lower p κ) (hq : Lower q κ) (hk : 0 < k)
    (hd : distance k a p q ≤ d) (s : ℕ) (f : (↥(box s) → A) → ℝ)
    (hb : ∀ x, |f x| ≤ M) (hM : 0 ≤ M) :
    |direct (record p q (box s)) f| ≤ 4 * ‖(Hilbert.tests q).expand (box s) f‖ +
      2 * M * (2 * ((1 + (s : ℝ)) ^ a * d)) ^ k := by
  let P := record p q (box s)
  let Q := Hilbert.sample q (positive hq hκ)
  let v := ‖(Hilbert.tests q).expand (box s) f‖
  have htotal : ∑ x ∈ P.atoms, P.q x = 1 := total q (box s)
  have hconst : square P (fun _ => 1) = 1 := by
    simp only [square, one_pow, mul_one, htotal, Real.sqrt_one]
  have hnorm : square P f = v := by
    have h := Q.norm_expand (box s) f
    change v ^ 2 = ∑ x ∈ P.atoms, P.q x * f x ^ 2 at h
    change Real.sqrt (∑ x ∈ P.atoms, P.q x * f x ^ 2) = v
    rw [← h, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hweighted : ∑ x ∈ P.atoms, P.q x * |f x| ≤ v := by
    have h := weighted P (fun _ => 1) f
    simpa only [abs_one, mul_one, hconst, hnorm, one_mul] using h
  have hpoint (x : P.Ω) (hx : x ∈ P.atoms) :
      |(P.p x - P.q x) * f x| ≤ 4 * (P.q x * |f x|) +
        (2 * M * 2 ^ k) * ((P.p x + P.q x) / 2 * |contrast (P.p x) (P.q x)| ^ k) := by
    have hp₀ := P.left x hx
    have hq₀ := P.right x hx
    have hsum := add_nonneg hp₀ hq₀
    have habs : |P.p x - P.q x| ≤ P.p x + P.q x := by
      simpa only [abs_of_nonneg hp₀, abs_of_nonneg hq₀] using abs_sub (P.p x) (P.q x)
    rw [abs_mul]
    by_cases hg : |contrast (P.p x) (P.q x)| ≤ 1 / 2
    · have hpos : 0 < P.p x + P.q x := add_pos (positive hp hκ (box s) x) (positive hq hκ (box s) x)
      rw [contrast, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hg
      have hgood : P.p x + P.q x ≤ 4 * P.q x := by
        linarith only [(le_abs_self (P.p x - P.q x)).trans hg]
      calc
        _ ≤ (4 * P.q x) * |f x| := mul_le_mul_of_nonneg_right (habs.trans hgood) (abs_nonneg _)
        _ ≤ _ := by rw [mul_assoc]; exact le_add_of_nonneg_right (by positivity)
    · have hbad : 1 ≤ (2 * |contrast (P.p x) (P.q x)|) ^ k :=
        one_le_pow₀ (by linarith only [lt_of_not_ge hg])
      calc
        _ ≤ (P.p x + P.q x) * M := mul_le_mul habs (hb x) (abs_nonneg _) hsum
        _ ≤ ((P.p x + P.q x) * M) * (2 * |contrast (P.p x) (P.q x)|) ^ k :=
          le_mul_of_one_le_right (mul_nonneg hsum hM) hbad
        _ = (2 * M * 2 ^ k) * ((P.p x + P.q x) / 2 * |contrast (P.p x) (P.q x)| ^ k) := by
          rw [mul_pow]
          ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hmoment : P.moment k ≤ ((1 + (s : ℝ)) ^ a * d) ^ k := by
    refine (moment_le hk a p q s).trans (pow_le_pow_left₀ ?_
      (mul_le_mul_of_nonneg_left hd (by positivity)) _)
    exact mul_nonneg (by positivity) (distance_nonneg k a p q)
  calc
    |direct P f| ≤ ∑ x ∈ P.atoms, |(P.p x - P.q x) * f x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ P.atoms, (4 * (P.q x * |f x|) +
        (2 * M * 2 ^ k) * ((P.p x + P.q x) / 2 * |contrast (P.p x) (P.q x)| ^ k)) :=
      sum_le_sum hpoint
    _ = 4 * (∑ x ∈ P.atoms, P.q x * |f x|) + (2 * M * 2 ^ k) * P.moment k := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, Pair.moment]
    _ ≤ 4 * v + (2 * M * 2 ^ k) * ((1 + (s : ℝ)) ^ a * d) ^ k :=
      add_le_add (mul_le_mul_of_nonneg_left hweighted (by positivity))
        (mul_le_mul_of_nonneg_left hmoment (by positivity))
    _ = _ := by rw [mul_assoc (2 * M), ← mul_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal
end
