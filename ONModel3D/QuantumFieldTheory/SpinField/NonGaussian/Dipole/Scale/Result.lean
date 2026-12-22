module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Scale.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Axis

/-! Average the axial lower comparison on an inner cube to control the
second harmonic at any fixed fraction of the observation radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole

open MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (exists_dist_eq_coord)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem inner_volume {l r M : ℕ} (hl : l ≤ M * r) :
    (box l).card ≤ (4 * M + 1)^3 * (box (min l (r/3))).card := by
  rw [Pressure.box_card, Pressure.box_card, ← mul_pow]
  apply Nat.pow_le_pow_left
  rcases le_total l (r/3) with h | h
  · rw [min_eq_left h]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  · rw [min_eq_right h]
    have h' := hl.trans (Nat.mul_le_mul_left M (show r ≤ 2 * (2 * (r/3) + 1) by omega))
    linarith only [h', Nat.zero_le (r/3)]

private theorem axial_mass (hν : IsFreeBoundaryState betaChi ν)
    (hpos : ∀ z : Site, Charge.axial ν (∑ j, (z j).natAbs) ≤ Charge.kernel ν z)
    (l r : ℕ) :
    ((box (min l (r/3))).card : ℝ) * Charge.axial ν r ≤ Charge.mass ν l := by
  let p := min l (r/3)
  have hsum (z : Site) (hz : z ∈ box p) : (∑ j, (z j).natAbs) ≤ r := by
    have hcoord (j : Fin 3) : (z j).natAbs ≤ p := by
      have := (Pressure.box_mem_iff z p).mp hz j
      omega
    have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin 3))
      (fun j => (z j).natAbs) p (fun j _ => hcoord j)
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact h.trans (by unfold p; omega)
  calc
    _ = ∑ _z ∈ box p, Charge.axial ν r := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Charge.mass ν p := Finset.sum_le_sum fun z hz =>
      (Charge.axial_antitone hν (hsum z hz)).trans (hpos z)
    _ ≤ _ := Charge.mass_mono hν (min_le_left _ _)

theorem harmonic_far_of_position (hν : IsFreeBoundaryState betaChi ν)
    (hpos : ∀ z : Site, Charge.axial ν (∑ j, (z j).natAbs) ≤ Charge.kernel ν z) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 0 < l → ∀ x y : Site, (l : ℝ) ≤ M * dist x y →
      Charge.kernel ν (x-y) ≤ C * harmonic ν l := by
  let C := ((4 * M + 1 : ℕ) : ℝ)^3
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro l _ x y h
  obtain ⟨i, hi⟩ := exists_dist_eq_coord (x-y) 0
  rw [dist_zero_right, Pi.zero_apply, Int.cast_zero, sub_zero, ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.cast_natCast] at hi
  rw [dist_eq_norm, hi] at h
  let r := ((x-y) i).natAbs
  have hl : l ≤ M * r := by exact_mod_cast h
  have hc : ((box l).card : ℝ) ≤ C * (box (min l (r/3))).card := by
    unfold C
    exact_mod_cast inner_volume hl
  have hv : 0 < ((box l).card : ℝ) := by rw [Pressure.box_card]; positivity
  refine (Charge.kernel_le_axial hν (x-y) i).trans ?_
  rw [harmonic, ← mul_div_assoc, le_div_iff₀ hv, mul_comm]
  refine (mul_le_mul_of_nonneg_right hc (Charge.axial_nonneg hν r)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (axial_mass hν hpos l r) hC.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole
