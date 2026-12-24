module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Macro.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Mixed.Crossing
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Fusion.Average
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Average the two double insertions in a cube of radius one sixth
of their separation. Two ordinary labels remain free throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Macro

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : ℕ} {x y : Site}

theorem sum_block_le (hν : IsFreeBoundaryState β ν) (r : ℕ) {D : Finset Site}
    (h : ∀ x ∈ D, ∀ y ∈ D, x-y ∈ box l) :
    (∑ x ∈ D, ∑ y ∈ D, block ν r x y) ≤
      9 * Charge.variance ν r * (D.card * Charge.mass ν l) := by
  have hm := Mixed.power_one_le_variance hν r D
  rw [Mixed.power_one, Mixed.power_zero hν] at hm
  have hs := Encounter.secondTotal_sq_le hν h
  rw [Encounter.secondTotal_sq hν] at hs
  exact hm.trans (mul_le_mul_of_nonneg_left hs
    (mul_nonneg (by norm_num) (Charge.variance_pos hν _).le))

private theorem short (hx : x ∈ box (l/6)) (hy : y ∈ box (l/6)) :
    (∑ j, ((y-x) j).natAbs) ≤ l ∧ y-x ∈ box l := by
  have h (i : Fin 3) : ((y-x) i).natAbs ≤ 2*(l/6) := by
    rw [Pi.sub_apply]
    have := (Pressure.box_mem_iff _ _).mp hx i
    have := (Pressure.box_mem_iff _ _).mp hy i
    omega
  constructor
  · rw [Fin.sum_univ_three]
    have := h 0
    have := h 1
    have := h 2
    omega
  · apply (Pressure.box_mem_iff _ _).mpr
    intro i
    have := h i
    omega

private theorem inner (hν : IsFreeBoundaryState β ν) (r : ℕ)
    (hx : x ∈ box (l/6)) (hy : y ∈ box (l/6)) :
    block ν r 0 (Pi.single 0 (l : ℤ)) ≤ 64 * block ν (r+5*l) x y := by
  refine (axis_block hν (short hx hy).1 r).trans (mul_le_mul_of_nonneg_left
    (recenter hν ?_) (by norm_num))
  intro z hz
  apply (Pressure.box_mem_iff _ _).mpr
  intro i
  rw [Pi.add_apply]
  have := (Pressure.box_mem_iff _ _).mp hx i
  have := (Pressure.box_mem_iff _ _).mp hz i
  omega

def averageConstant : ℝ := 64 * 9 * 11^3

theorem averageConstant_pos : 0 < averageConstant := by unfold averageConstant; positivity

theorem axis_average (hν : IsFreeBoundaryState β ν) (r l : ℕ) :
    block ν r 0 (Pi.single 0 (l : ℤ)) ≤
      averageConstant * Charge.variance ν (r+5*l) * harmonic ν l := by
  let D := box (l/6)
  have hD : 0 < (D.card : ℝ) := by unfold D; rw [Pressure.box_card]; positivity
  have hv : 0 < ((box l).card : ℝ) := by rw [Pressure.box_card]; positivity
  have hcard : ((box l).card : ℝ) ≤ 11^3 * (D.card : ℝ) := by
    unfold D
    rw [Pressure.box_card, Pressure.box_card, Nat.cast_pow, Nat.cast_pow, ← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left (show 2*l+1 ≤ 11*(2*(l/6)+1) by omega) 3
  have hd := sum_block_le (l := l) hν (r+5*l) (D := D) fun _ hx _ hy => (short hy hx).2
  have hs := Finset.sum_le_sum (s := D) fun _ hx =>
    Finset.sum_le_sum (s := D) fun _ hy => inner hν r hx hy
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hm : Charge.mass ν l ≤ 11^3 * (D.card : ℝ) * harmonic ν l := by
    rw [harmonic, ← mul_div_assoc, le_div_iff₀ hv]
    exact (mul_le_mul_of_nonneg_right hcard (Charge.mass_pos hν l).le).trans'
      (le_of_eq (mul_comm _ _))
  apply le_of_mul_le_mul_left _ hD
  apply le_of_mul_le_mul_left _ hD
  refine (hs.trans (mul_le_mul_of_nonneg_left hd (by norm_num))).trans ?_
  have hc := Charge.variance_pos hν (r+5*l)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm hD.le) (show 0 ≤ 9 * Charge.variance ν (r+5*l) by positivity))
      (show (0:ℝ) ≤ 64 by norm_num)).trans_eq ?_
  unfold averageConstant
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Macro
end
