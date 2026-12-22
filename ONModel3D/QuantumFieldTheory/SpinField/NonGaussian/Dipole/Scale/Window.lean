module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Scale.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Center
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Box
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower.Row
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Fusion.Result

/-! Bounds on the standard deviation of a constant magnetic window.
The comparison for the inner charge-two axis includes a zero inner
radius, as required at the first few lattice scales. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Charge (variance variance_pos)
open QFTInfra.LatticeMaximalCorrelation (exists_dist_eq_coord)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r l R : ℕ}

theorem volume_sum_le (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    (box R).card * boxSum ν R ≤ 8 * variance ν R := by
  have h := Finset.sum_le_sum (s := box R) fun _ hx => Charge.Lower.row_lower hν hx
  rwa [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Charge.Lower.rows hν] at h

theorem weight_sum_le (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    Charge.weight ν R * boxSum ν R ≤ Real.sqrt 8 * Real.sqrt (magnetic ν R) := by
  have hp := variance_pos hν R
  have hx := Threshold.boxSum_pos hν R
  have hm := magnetic_pos hν R
  have hv : 0 < ((box R).card : ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Charge.weight_sq hν, mul_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt hm.le, magnetic, inv_mul_eq_div, ← mul_div_assoc, div_le_div_iff₀ hp hv]
  exact (le_of_eq (by ring : boxSum ν R ^ 2 * (box R).card =
    (box R).card * boxSum ν R * boxSum ν R)).trans
    ((mul_le_mul_of_nonneg_right (volume_sum_le hν R) hx.le).trans_eq (by ring))

theorem variance_mono (hν : IsFreeBoundaryState betaChi ν) : Monotone (variance ν) := by
  intro r R hr
  rw [Charge.variance_eq_sum hν, Charge.variance_eq_sum hν]
  have hs := Critical.Cut.box_subset hr
  refine (Finset.sum_le_sum fun o _ =>
    Finset.sum_le_sum_of_subset_of_nonneg hs (f := fun z => spinTwoPoint ν (z-o))
      (fun _ _ _ => Threshold.twoPoint_nonneg hν _)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => Threshold.twoPoint_nonneg hν _

theorem variance_seven (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R → ∀ l : ℕ, l ≤ R →
      variance ν (7*l) ≤ C * variance ν R := by
  let B := 216 * 36 * Critical.slidingConstant
  have hb : 0 < B := by have := Critical.slidingConstant_pos; unfold B; positivity
  refine ⟨B*B, by positivity, fun R hR l hl => ?_⟩
  rw [mul_assoc]
  exact (variance_mono hν (show 7*l ≤ 3*(3*R) by omega)).trans
    ((Encounter.variance_triple_le hν (R := 3*R) (by omega)).trans
      (mul_le_mul_of_nonneg_left (Encounter.variance_triple_le hν hR) hb.le))

theorem axial_eighth (hν : IsFreeBoundaryState betaChi ν) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l R : ℕ, l ≤ R → R ≤ M*l →
      Real.sqrt (Charge.axial ν (l/8)) ≤ C * Real.sqrt (harmonic ν R) := by
  let N := (M+1)^3 * 15^3
  have hn : 0 < (N : ℝ) := by unfold N; positivity
  refine ⟨Real.sqrt (125 * N), by positivity, fun l R hl hr => ?_⟩
  have hc : (box R).card ≤ N * (box (l/8)).card := by
    have h := Charge.Cube.card_le_mul (Nat.succ_pos M)
      (hr.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    unfold N
    rw [mul_assoc]
    refine h.trans (Nat.mul_le_mul_left _ ?_)
    rw [Pressure.box_card, Pressure.box_card, ← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [mul_assoc]
  exact (Charge.axial_upper hν _).trans (mul_le_mul_of_nonneg_left
    (Charge.mean_le_of_card hν (by omega) hc) (by norm_num))

theorem separated_axis {M : ℕ} {x y : Site} (hR : 0 < R)
    (hxy : (R : ℝ) ≤ M * dist x y) :
    ∃ (i : Fin 3) (l : ℕ), 0 < l ∧ l ≤ R ∧ R ≤ (M+1)*l ∧ l ≤ (y i - x i).natAbs := by
  obtain ⟨i,hi⟩ := exists_dist_eq_coord y x
  rw [dist_comm,hi,← Int.cast_sub,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] at hxy
  let t := (y i - x i).natAbs
  have ht : R ≤ M*t := by exact_mod_cast hxy
  have hp : 0 < t := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at ht; omega)
  refine ⟨i,min R t, lt_min hR hp, min_le_left _ _, ?_, min_le_right _ _⟩
  rw [mul_min_of_nonneg _ _ (Nat.zero_le _)]
  exact le_min (Nat.le_mul_of_pos_left _ (Nat.succ_pos M))
    (ht.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole
