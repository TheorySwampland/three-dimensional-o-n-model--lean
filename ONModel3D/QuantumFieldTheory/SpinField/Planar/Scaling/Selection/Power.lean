module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Definition
import UniqueCFT.Selection.ChartPower
import Mathlib.Tactic.Linarith

/-! A signed power of the energy pays for each step with quadratic gain.
On the remaining steps the same endpoint bounds control the loss. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open UniqueCFT.Selection

private theorem endpoint_power {x A w δ q : ℝ} (hA : 0 ≤ A) (hw : 0 ≤ w)
    (hx : |x| ≤ A * w ^ (1 + δ)) (hq : 0 ≤ q) :
    |x| ^ q ≤ A ^ q * w ^ ((1 + δ) * q) := by
  apply (Real.rpow_le_rpow (abs_nonneg x) hx hq).trans
  rw [Real.mul_rpow hA (Real.rpow_nonneg hw _), Real.rpow_mul hw]

private theorem signedPower_bound {p : ℝ} (hp : p ≤ 1) (x : ℝ) :
    |signedPower p x| ≤ |x| ^ (1 - p) := by
  have bound (y : ℝ) (hy : y ≤ |x|) :
      (max y 0) ^ (1 - p) ≤ |x| ^ (1 - p) :=
    Real.rpow_le_rpow (le_max_right _ _) (max_le hy (abs_nonneg x)) (sub_nonneg.mpr hp)
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (Real.rpow_nonneg (le_max_right _ _) _)).trans (bound x (le_abs_self x)),
     (sub_le_self _ (Real.rpow_nonneg (le_max_right _ _) _)).trans (bound (-x) (neg_le_abs x))⟩

private theorem small_step {x y w ε δ B : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hw : 0 ≤ w) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hsmall : w ≤ 2 * ε)
    (hB : 0 ≤ B) (hx : |x| ≤ B * w ^ δ) (hy : |y| ≤ B * w ^ δ) :
    w ≤ y - x + (2 + 4 * B) * ε ^ δ := by
  have hpow : w ^ δ ≤ 2 * ε ^ δ := by
    apply (Real.rpow_le_rpow hw hsmall hδ.le).trans
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hε]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hδ')
      (Real.rpow_nonneg hε _)
  linarith only [hsmall, Real.self_le_rpow_of_le_one hε hε' hδ',
    mul_le_mul_of_nonneg_left hpow hB, (le_abs_self x).trans hx, (neg_le_abs y).trans hy]

/-- The primitive and both constants are fixed before choosing the step.
In particular the two endpoint estimates use only the initial cost, even
when the next point lies outside the chart. -/
theorem exists_control {w ε U : ℕ → ℝ} {a A δ : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hε : ∀ i, 0 ≤ ε i) (hε' : ∀ i, ε i ≤ 1) :
    ∃ (H : ℕ → ℝ) (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ i, Gain w ε U a A δ i → Control w ε H c C δ i := by
  have hpos : 0 < 1 + δ := add_pos zero_lt_one hδ
  let d : PowerControl := {
    p := (1 + δ)⁻¹
    a := a
    b := A ^ (1 + δ)⁻¹
    c := 1
    nonneg := (inv_pos.mpr hpos).le
    lt_one := inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ hδ)
    gain := ha
    slope := Real.rpow_nonneg hA.le _
    speed := zero_le_one }
  have hp : (1 + δ) * d.p = 1 := mul_inv_cancel₀ hpos.ne'
  have hq : (1 + δ) * (1 - d.p) = δ := by rw [mul_sub, hp, mul_one, add_sub_cancel_left]
  let B := |d.b * d.c / ((1 - d.p) * d.a)| * A ^ (1 - d.p)
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hA.le _)
  have hC : 0 < 2 + 4 * B := by linarith only [hB]
  refine ⟨fun i => d.primitive (U i), 1, 2 + 4 * B, zero_lt_one, hC, ?_⟩
  rintro i ⟨hgain, hx, hy⟩
  have bound {x : ℝ} (h : |x| ≤ A * w i ^ (1 + δ)) :
      |d.primitive x| ≤ B * w i ^ δ := by
    unfold PowerControl.primitive B
    rw [abs_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (signedPower_bound d.lt_one.le x).trans
    rw [← hq]
    exact endpoint_power hA.le (hw i) h (sub_nonneg.mpr d.lt_one.le)
  have enlarge := mul_le_mul_of_nonneg_right (show B ≤ 2 + 4 * B by linarith only [hB])
    (Real.rpow_nonneg (hw i) δ)
  refine ⟨?_, (bound hx).trans enlarge, (bound hy).trans enlarge⟩
  rw [one_mul]
  rcases le_total (2 * ε i) (w i) with hlarge | hsmall
  · have slope {x : ℝ} (h : |x| ≤ A * w i ^ (1 + δ)) : |x| ^ d.p ≤ d.b * w i := by
      have hle := endpoint_power hA.le (hw i) h d.nonneg
      rw [hp, Real.rpow_one] at hle
      exact hle
    have step : d.Step (U i) (U (i+1)) (w i) :=
      ⟨hw i, hgain hlarge, slope hx, slope hy⟩
    have hle := d.step_le step
    change 1 * w i ≤ _ at hle
    rw [one_mul] at hle
    exact hle.trans (le_add_of_nonneg_right (mul_nonneg hC.le (Real.rpow_nonneg (hε i) _)))
  · exact small_step hδ hδ' (hw i) (hε i) (hε' i) hsmall hB (bound hx) (bound hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
