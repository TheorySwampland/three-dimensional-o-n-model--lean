module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Jet.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Estimate the exact reciprocal of the annular density together with a private test on each of the three records. The exponent is independent of the size of the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

private theorem power_sum {A B D E F G : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (he : 0 ≤ E) (hf : 0 ≤ F) (hg : 0 ≤ G) :
    (A * (B*D) * (E*F*G))^2 ≤ A^12 + B^12 + D^12 + E^12 + F^12 + G^12 := by
  let L := max (max (max (max (max A B) D) E) F) G
  have h : A ≤ L ∧ B ≤ L ∧ D ≤ L ∧ E ≤ L ∧ F ≤ L ∧ G ≤ L := by
    unfold L
    repeat' constructor
    all_goals simp only [le_max_iff,le_refl,true_or,or_true]
  obtain ⟨ha',hb',hd',he',hf',hg'⟩ := h
  have hl := ha.trans ha'
  calc
    _ ≤ (L * (L*L) * (L*L*L))^2 := by gcongr
    _ = L^12 := by ring
    _ ≤ _ := by
      unfold L
      have h₀ {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
          max u v ^ 12 ≤ u ^ 12 + v ^ 12 := by
        rcases le_total u v with h|h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (by positivity)
        rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      exact (h₀ (by positivity) hg).trans (add_le_add
        ((h₀ (by positivity) hf).trans (add_le_add
          ((h₀ (by positivity) he).trans (add_le_add
            ((h₀ (by positivity) hd).trans (add_le_add (h₀ ha hb) le_rfl)) le_rfl)) le_rfl)) le_rfl)

variable (k : ℕ) (d u v e f g : Direction)

def reserve :=
  (1 + testNorm k 1 d)^(k*12) + (1 + testNorm k 1 u)^12 + (1 + testNorm k 1 v)^12 +
    testNorm k 1 e^12 + testNorm k 1 f^12 + testNorm k 1 g^12

def scale :=
  (k+1:ℝ) * ((1 + testNorm k 1 d)^k *
    ((1 + testNorm k 1 u) * (1 + testNorm k 1 v)) *
    (testNorm k 1 e * testNorm k 1 f * testNorm k 1 g))

theorem scale_squared :
    scale k d u v e f g ^ 2 ≤ (k+1:ℝ)^2 * reserve k d u v e f g := by
  rw [scale,mul_pow,reserve,pow_mul]
  have h (x : Direction) : 0 ≤ 1 + testNorm k 1 x := add_nonneg zero_le_one (apply_nonneg ..)
  exact mul_le_mul_of_nonneg_left
    (power_sum (pow_nonneg (h d) _) (h u) (h v) (apply_nonneg ..)
      (apply_nonneg ..) (apply_nonneg ..)) (sq_nonneg _)

theorem scale_bound (hd : coeff 0 d = 1) :
    testNorm k 1 (d⁻¹ * (e*f*g)) ≤ scale k d u v e f g ∧
    testNorm k 1 ((u*v) * (d⁻¹ * (e*f*g))) ≤ scale k d u v e f g := by
  have h (x : Direction) := apply_nonneg (testNorm k 1) x
  have hm := Screen.inverse_bound (show constantCoeff d = 1 by
    rw [← coeff_zero_eq_constantCoeff_apply,hd]) k
  have hp : testNorm k 1 (e*f*g) ≤ testNorm k 1 e * testNorm k 1 f * testNorm k 1 g :=
    (map_mul_le_mul ..).trans (mul_le_mul_of_nonneg_right (map_mul_le_mul ..) (h g))
  have ht := (map_mul_le_mul (testNorm k 1) d⁻¹ (e*f*g)).trans
    (mul_le_mul hm hp (h _) ((h _).trans hm))
  have hv : 1 ≤ (1 + testNorm k 1 u)*(1 + testNorm k 1 v) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (h u)) (le_add_of_nonneg_right (h v))
  have hr : testNorm k 1 (u*v) ≤ (1 + testNorm k 1 u)*(1 + testNorm k 1 v) :=
    (map_mul_le_mul ..).trans (mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (le_add_of_nonneg_left zero_le_one) (h v) (add_nonneg zero_le_one (h u)))
  have hl := mul_le_mul_of_nonneg_left ht (zero_le_one.trans hv)
  rw [scale]
  constructor
  · exact ((le_mul_of_one_le_left (h _) hv).trans hl).trans_eq (by ring)
  exact ((map_mul_le_mul ..).trans
    (mul_le_mul hr ht (h _) (zero_le_one.trans hv))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
