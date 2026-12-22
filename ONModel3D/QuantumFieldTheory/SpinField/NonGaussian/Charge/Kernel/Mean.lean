module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Shell

/-! Inner averages bound the charge and magnetic kernels. The charge
argument uses only the one-norm comparison. The magnetic estimate uses
the existing full-spin pointwise bound at an arbitrary inner radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {r R L M : ℕ} {z : Site}

theorem mean_le_of_card (hν : IsFreeBoundaryState betaChi ν)
    (hr : r ≤ R) (hcard : (box R).card ≤ M * (box r).card) :
    mass ν r / (box r).card ≤ M * (mass ν R / (box R).card) := by
  rw [← mul_div_assoc,div_le_div_iff₀ (Nat.cast_pos.mpr (Cube.card_pos r))
    (Nat.cast_pos.mpr (Cube.card_pos R))]
  have hc : ((box R).card : ℝ) ≤ M * ((box r).card : ℝ) := by exact_mod_cast hcard
  exact (mul_le_mul (mass_mono hν hr) hc (by positivity) (mass_pos hν R).le).trans_eq
    (by ring)

theorem axial_le_mean_of_position (hν : IsFreeBoundaryState betaChi ν)
    (hposition : ∀ x : Site, axial ν (∑ i, (x i).natAbs) ≤ kernel ν x) (r : ℕ) :
    axial ν (3*r) ≤ mass ν r / (box r).card := by
  have hs := Finset.sum_le_sum (s := box r) (f := fun _ => axial ν (3*r))
    (fun x hx => (axial_antitone hν (Cube.l1_le hx)).trans (hposition x))
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm] at hs
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Cube.card_pos r))).mpr hs

theorem axial_upper_of_position (hν : IsFreeBoundaryState betaChi ν)
    (hposition : ∀ x : Site, axial ν (∑ i, (x i).natAbs) ≤ kernel ν x) (R : ℕ) :
    axial ν R ≤ 125 * (mass ν R / (box R).card) := by
  have hc : (box R).card ≤ 125 * (box (R/3)).card := by
    rw [Pressure.box_card,Pressure.box_card,show (125 : ℕ) = 5^3 by decide,← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  refine (axial_antitone hν (show 3*(R/3) ≤ R by omega)).trans ?_
  refine (axial_le_mean_of_position hν hposition _).trans ?_
  simpa only [Nat.cast_ofNat] using mean_le_of_card hν (by omega) hc

theorem charge_upper_of_position (hν : IsFreeBoundaryState betaChi ν)
    (hposition : ∀ x : Site, axial ν (∑ i, (x i).natAbs) ≤ kernel ν x)
    (hr : r ≤ R) (hc : (box R).card ≤ M * (box r).card)
    (hz : 3*r ≤ (z 0).natAbs) :
    kernel ν z ≤ M * (mass ν R / (box R).card) :=
  (kernel_le_axial hν z 0).trans ((axial_antitone hν hz).trans
    ((axial_le_mean_of_position hν hposition r).trans (mean_le_of_card hν hr hc)))

theorem magnetic_upper_of_coordinate (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hrR : r ≤ R) (h : R ≤ L*r)
    (hM : 27 * pointDecayConstant * (L : ℝ)^3 ≤ M) (hz : r ≤ (z 0).natAbs) :
    twoPoint ν z ≤ M * (boxSum ν R / (box R).card) := by
  have hR := hr.trans_le hrR
  have hp := Threshold.boxSum_pos hν R
  have hk := pointDecayConstant_pos
  have hc : ((box R).card : ℝ) ≤ 27 * (R : ℝ)^3 := by
    rw [Pressure.box_card]
    push_cast
    have hm : (1 : ℝ) ≤ R := by exact_mod_cast hR
    exact (pow_le_pow_left₀ (by positivity) (show 2 * (R : ℝ) + 1 ≤ 3 * R by linarith) 3).trans_eq
      (by ring)
  refine (Threshold.twoPoint_le_axial hν z 0).trans
    ((Threshold.axial_antitone hν hz).trans ((Threshold.axial_upper_of_le_mul hν hr hrR h).trans ?_))
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity)
    (Nat.cast_pos.mpr (Cube.card_pos R))]
  calc
    _ ≤ pointDecayConstant * (L : ℝ)^3 * boxSum ν R * (27 * (R : ℝ)^3) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 27 * pointDecayConstant * (L : ℝ)^3 * boxSum ν R * (R : ℝ)^3 := by ring
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
