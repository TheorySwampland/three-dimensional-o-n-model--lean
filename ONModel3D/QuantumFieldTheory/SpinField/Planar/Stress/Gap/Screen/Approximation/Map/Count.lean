module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Tuple
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! # Total mass of the discrete window coefficients -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter
open Construction
open Construction.Response (mesh mesh_val)

namespace Approximation

open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {f : ℕ → Site → Site} {w : ℕ → Site → ℝ} {A d r m : ℕ}
    {C δ ε : ℝ}

theorem count_shell (hr : 0 < r) :
    ((shell r).card : ℝ) * (mesh r).val^3 ≤ 37^3 := by
  have hl : (shell r).card ≤ (37*r)^3 := by
    refine (Finset.card_le_card (show shell r ⊆ box (18*r) from Finset.sdiff_subset)).trans ?_
    rw [box_card]
    exact Nat.pow_le_pow_left (by omega) _
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
    (pow_nonneg (mesh r).property.le 3)).trans_eq ?_
  rw [mesh_val hr]
  push_cast
  field_simp

theorem count_tuples (hr : 0 < r) (Y : Finset (Fin m → ↥(shell r))) :
    (Y.card : ℝ) * ((mesh r).val^3)^m ≤ (37^3)^m := by
  have hY : Y.card ≤ (shell r).card ^ m := by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using Finset.card_le_univ Y
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hY)
    (pow_nonneg (pow_nonneg (mesh r).property.le 3) m)).trans ?_
  rw [Nat.cast_pow, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mesh r).property.le 3))
    (count_shell hr) _

variable {L : ℝ}

theorem weights_le (P : Monomial r) (hp : P.Bound ν d C)
    (x : Fin P.degree → ↥(shell r)) :
    |∏ i, P.weight i (x i).val| ≤ (C / Report.unit ν r)^P.degree := by
  rw [Finset.abs_prod, ← Fin.prod_const P.degree]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hp.weight _ _

theorem weighted_error (hC : 0 < C) (hL : 0 < L)
    (hu : (Report.unit ν r)⁻¹ ≤ L * Report.scale z r)
    {a b : ℝ} (ha : |a| ≤ (C / Report.unit ν r)^m)
    (hb : (z (mesh r)).val^m * |b| ≤ ε) :
    |a * b| ≤ ((mesh r).val^3)^m * ((C * L)^m * ε) := by
  have hU : 0 ≤ Report.unit ν r := Real.sqrt_nonneg _
  have hD : C / Report.unit ν r ≤ (mesh r).val^3 * (C * L) * (z (mesh r)).val := by
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left hu hC.le).trans_eq ?_
    unfold Report.scale
    ring
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right
    (ha.trans (pow_le_pow_left₀ (by positivity) hD _)) (abs_nonneg _)).trans ?_
  rw [mul_pow, mul_pow, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity))
    (pow_nonneg (pow_nonneg (mesh r).property.le _) _)

def mass (C L : ℝ) (d : ℕ) : ℝ := (1 + 37^3 * (C * L)) ^ d

theorem mass_pos (hC : 0 < C) (hL : 0 < L) (d : ℕ) : 0 < mass C L d := by
  unfold mass
  positivity

theorem total_error (hr : 0 < r) (hC : 0 < C) (hL : 0 < L) (hε : 0 < ε)
    (hu : (Report.unit ν r)⁻¹ ≤ L * Report.scale z r)
    (P : Monomial r) (hp : P.Bound ν d C) (Y : Finset (Fin P.degree → ↥(shell r)))
    (b : (Fin P.degree → ↥(shell r)) → ℝ)
    (hb : ∀ x ∈ Y, (z (mesh r)).val^P.degree * |b x| ≤ ε) :
    |∑ x ∈ Y, (∏ i, P.weight i (x i).val) * b x| ≤ mass C L d * ε := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := Y) (fun x hx => weighted_error hC hL hu
    (weights_le P hp x) (hb x hx))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (count_tuples hr Y) (by positivity)).trans ?_
  rw [← mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ hε.le
  exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one)
    _).trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hp.degree)

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
