module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Replace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local exceptional masses and common replacement errors bound
the final contrast of the two complete histories. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Finset
open Meet (Pair contrast)
open Meet.Sparse (History)
open scoped Classical

private theorem log_bad_le (P : Pair) {u : ℝ} (hu : 0 ≤ u) (hu' : 4 * u ≤ 1) :
    P.mass (4 * u) ≤ 2 * badMass P u := by
  rw [Pair.mass, Pair.bad, badMass, sum_filter, sum_filter, mul_sum]
  apply sum_le_sum
  intro x hx
  let p := P.p x
  let q := P.q x
  have hm := add_nonneg (P.left x hx) (P.right x hx)
  change (if ¬ (0 < p ∧ 0 < q ∧ |Real.log (p / q)| ≤ 4 * u) then p + q else 0) ≤
    2 * (if u < |contrast p q| then (p + q) / 2 else 0)
  by_cases hb : u < |contrast p q|
  · rw [ite_eq_left hb, show 2 * ((p + q) / 2) = p + q by ring]
    split
    · exact le_rfl
    · exact hm
  rw [ite_eq_right hb, mul_zero]
  by_cases hz : p + q = 0
  · rw [hz]
    split <;> exact le_rfl
  have hpos : 0 < p + q := lt_of_le_of_ne hm (Ne.symm hz)
  have hgood := Meet.log_of_contrast hpos (mul_nonneg zero_le_four hu) hu'
    (by simpa using le_of_not_gt hb)
  rw [ite_eq_right (not_not_intro hgood)]

private theorem contrast_le_ratio {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    |contrast p q| ≤ |p / q - 1| := by
  rw [contrast, abs_div, abs_of_pos (add_pos hp hq), div_sub' hq.ne', mul_one, abs_div, abs_of_pos hq]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hq (le_add_of_nonneg_left hp.le)

private theorem accurate_badMass {F : History} {u μ E R x : ℝ}
    (h : F.Accurate u μ E R) (hR : R ≤ x) : badMass F.law x ≤ μ / 2 := by
  obtain ⟨g, _, hm, hg⟩ := h
  have hs : F.law.atoms.filter (fun y => x < |contrast (F.law.p y) (F.law.q y)|)
      ⊆ F.law.atoms \ g := by
    intro y hy
    obtain ⟨hy, hb⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨hy, fun hgy => ?_⟩
    obtain ⟨hp, hq, _, hr⟩ := hg y hgy
    exact (not_lt_of_ge ((contrast_le_ratio hp hq).trans (hr.trans hR))) hb
  calc
    _ ≤ ∑ y ∈ F.law.atoms \ g, (F.law.p y + F.law.q y) / 2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun y hy _ =>
        div_nonneg (add_nonneg (F.law.left y (mem_sdiff.mp hy).1)
          (F.law.right y (mem_sdiff.mp hy).1)) zero_le_two)
    _ ≤ _ := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right hm zero_le_two

theorem history_bad {F : History} {u b ε δ D x : ℝ}
    (hu : 0 ≤ u) (hu' : 4 * u ≤ 1) (hshield : F.Shield ε)
    (hloc : ∀ i < F.length, badMass (F.step i).joint.data u ≤ b ∧
      badMass (F.step i).prior.data u ≤ b)
    (hη : F.length * (2 * (4 * u)) ≤ (1 : ℝ) / 4)
    (hδ : 0 < δ) (hd : δ ≤ 1/16) (htv : F.length * (2 * ε) ≤ δ * D)
    (hx : 2 * (F.length * (2 * (4 * u)) + 12 * δ) ≤ x) :
    badMass F.law x ≤ (F.length * (4 * b) + 6 * D) / 2 := by
  have hscreen : F.Screen (4 * u) (2 * b) := by
    intro i hi
    exact ⟨(log_bad_le _ hu hu').trans (mul_le_mul_of_nonneg_left (hloc i hi).1 zero_le_two),
      (log_bad_le _ hu hu').trans (mul_le_mul_of_nonneg_left (hloc i hi).2 zero_le_two)⟩
  exact (accurate_badMass (History.replace hshield hscreen hη hδ hd htv) hx).trans_eq (by ring)

theorem history_bad_of_powers {F : History} {x : ℝ} {k : ℕ}
    (hx : 0 < x) (hx' : x ≤ 1/40) (hN : F.length * x ^ 7 ≤ 1)
    (hshield : F.Shield (x ^ (4 * k + 16)))
    (hloc : ∀ i < F.length, badMass (F.step i).joint.data (x ^ 12) ≤ x ^ (4 * k + 16) ∧
      badMass (F.step i).prior.data (x ^ 12) ≤ x ^ (4 * k + 16)) :
    badMass F.law (x ^ 4) ≤ x ^ (4 * k) := by
  have hunit : x ≤ 1 := hx'.trans (by norm_num)
  have hpow (n m : ℕ) (h : n ≤ m) : x ^ m ≤ x ^ n :=
    pow_le_pow_of_le_one hx.le hunit h
  have hmul (s : ℕ) : F.length * x ^ (7 + s) ≤ x ^ s := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg hx.le _) hN
  have h12 : F.length * x ^ 12 ≤ x ^ 5 := hmul 5
  have h16 : F.length * x ^ (4 * k + 16) ≤ x ^ (4 * k + 9) := by
    rw [show 4 * k + 16 = 7 + (4 * k + 9) by omega]
    exact hmul _
  have hη : F.length * (2 * (4 * x ^ 12)) ≤ 8 * x ^ 5 := by linarith only [h12]
  have hbad := history_bad (δ := x ^ 5) (D := x ^ (4 * k + 1)) (x := x ^ 4) (pow_nonneg hx.le 12)
    (show 4 * x ^ 12 ≤ 1 by linarith only [hpow 1 12 (by decide), hx'])
    hshield hloc (hη.trans (by linarith only [hpow 1 5 (by decide), hx']))
    (pow_pos hx 5) (show x ^ 5 ≤ 1/16 by
      exact (hpow 1 5 (by decide)).trans (by simpa only [pow_one] using hx'.trans (by norm_num)))
    ?_ ?_
  · calc
      _ ≤ 2 * x ^ (4 * k + 9) + 3 * x ^ (4 * k + 1) := by linarith only [hbad, h16]
      _ = x ^ (4 * k) * (2 * x ^ 9 + 3 * x) := by rw [pow_add, pow_add, pow_one]; ring
      _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hx.le _) (by
        linarith only [hpow 1 9 (by decide), hx'])
  · rw [← pow_add, show 5 + (4 * k + 1) = 4 * k + 6 by omega]
    calc
      _ = 2 * (F.length * x ^ (4 * k + 16)) := by ring
      _ ≤ 2 * x ^ (4 * k + 9) := mul_le_mul_of_nonneg_left h16 zero_le_two
      _ = x ^ (4 * k + 6) * (2 * x ^ 3) := by
        rw [show 4 * k + 9 = (4 * k + 6) + 3 by omega, pow_add, mul_left_comm]
      _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hx.le _) (by
        linarith only [hpow 1 3 (by decide), hx'])
  · calc
      _ ≤ 40 * x ^ 5 := by linarith only [hη]
      _ = x ^ 4 * (40 * x) := by rw [pow_succ x 4, mul_left_comm]
      _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hx.le _) (by linarith only [hx'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
