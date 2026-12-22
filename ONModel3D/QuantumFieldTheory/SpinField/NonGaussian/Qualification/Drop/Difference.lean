module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine transverse averaging and transfer convexity. The resulting
m^(-8) bound is summable over blocks with O(m^7) steps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open MeasureTheory Threshold

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r m : ℕ}

/-- Tested against the plane grid, the variation costs two units
and the mean costs 59, each measured in g(r)/m^8. -/
theorem long_axial_difference (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hm : 0 < m) :
    axial ν (256*r*m^7) - axial ν (256*r*m^7+r) ≤ 61 / (m : ℝ)^8 * axial ν r := by
  let I := Fin (m^6) × Fin (m^6)
  let z : I → Site := planeSite r
  let t := 256*r*m^7
  have ht : r ≤ t := le_trans (by omega : r ≤ 256*r)
    (Nat.le_mul_of_pos_right (256*r) (by positivity : 0 < m^7))
  have hl (a b : I) :
      axial ν t - axial ν (t+r) - 2 / (m : ℝ)^8 * axial ν r ≤
        planeDiff ν t r (z a - z b) := by
    apply sub_le_iff_le_add.mpr
    refine long_difference hν hr hm
      (by rw [Pi.sub_apply, show z a 0 = 0 from rfl, show z b 0 = 0 from rfl, sub_self]) ?_ ?_
    · rw [planeSite_sub_one]
      exact Nat.mul_le_mul_left _ (by have := a.1.isLt; have := b.1.isLt; omega)
    · rw [planeSite_sub_two]
      exact Nat.mul_le_mul_left _ (by have := a.2.isLt; have := b.2.isLt; omega)
  have h := (Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ => hl a b).trans
      ((plane_sum_drop hν z (fun _ => rfl) ht r).trans
        (Finset.sum_le_sum (s := Finset.univ) fun a _ => short_row hν hr hm a))
  simp only [Finset.sum_const, Finset.card_univ, I, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow] at h
  have hp : 0 < (m : ℝ)^6 * (m : ℝ)^6 := by positivity
  have hw := le_of_mul_le_mul_left h hp
  rw [show 61 / (m : ℝ)^8 * axial ν r =
    59 / (m : ℝ)^8 * axial ν r + 2 / (m : ℝ)^8 * axial ν r by ring, ← sub_le_iff_le_add]
  apply le_of_mul_le_mul_left _ hp
  exact hw.trans_eq (by field_simp)

theorem axial_block (hν : IsFreeBoundaryState betaChi ν) (t r n : ℕ) :
    axial ν t - axial ν (t+n*r) ≤ (n : ℝ) * (axial ν t - axial ν (t+r)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := plane_sum_drop hν (fun _ : Unit => (0 : Site)) (fun _ => rfl)
      (Nat.le_add_right t (n*r)) r
    simp [planeDiff] at h
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ]
    linarith only [ih, h]

/-- Doubling m uses exactly 256(2^7-1)m^7 increments of length r. -/
theorem axial_doubling (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hm : 0 < m) :
    axial ν (256*r*m^7) - axial ν (256*r*(2*m)^7) ≤
      2000000 / (m : ℝ) * axial ν r := by
  have h := (axial_block hν (256*r*m^7) r (32512*m^7)).trans
    (mul_le_mul_of_nonneg_left (long_axial_difference hν hr hm) (by positivity))
  rw [show 256*r*m^7+32512*m^7*r = 256*r*(2*m)^7 by ring] at h
  push_cast at h
  refine h.trans ?_
  have hcoef : 32512 * (m : ℝ)^7 * (61 / (m : ℝ)^8) ≤ 2000000 / m := by
    field_simp
    norm_num
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoef (axial_nonneg hν _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
