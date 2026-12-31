module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Power
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Scale
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! Compare the two correlations with their own volume-normalized sums.
Lower bounds include every point of a prescribed multiple of the cube.
Upper bounds apply as soon as one coordinate reaches the radius. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band

open MeasureTheory QuantumFieldTheory.SpinField
open NonGaussian.Threshold (boxSum_pos)
open NonGaussian.Charge (mass mass_pos kernel)
open Shift.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record

variable (b : Temperature) {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem first_lower (hν : IsFreeBoundaryState b.value ν) (T : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R → ∀ x ∈ box (T * R),
      c * (boxSum ν R / (R : ℝ)^3) ≤ correlation ν x := by
  have : NonGaussian.IsBoundaryPhase b.value := ⟨b.state⟩
  obtain ⟨η,c,_,hη,_,hc,_,hg⟩ := (contact_bounds b hν).growth
  have hh (R : ℕ) : NonGaussian.Charge.Regular (NonGaussian.boxSum ν) (3/2+η) c⁻¹ R := by
    intro s hs hsr
    have hp : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
    have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr (hs.trans hsr)
    rw [show (s : ℝ)/R = ((R : ℝ)/s)⁻¹ by rw [inv_div],
      Real.inv_rpow (by positivity),← mul_inv,le_inv_mul_iff₀ (by positivity)]
    exact (le_div_iff₀ (boxSum_pos hν _)).mp (hg s R hs hsr).1
  obtain ⟨d,hd,h⟩ := Axis.density_lower b hν (by linarith only [hη])
    (inv_pos.mpr hc) hh (3*T)
  refine ⟨d,hd,fun R hR x hx => (h R hR).trans (NonGaussian.Charge.twoPoint_axis_le hν ?_)⟩
  rw [mul_assoc]
  exact NonGaussian.Charge.Cube.l1_le hx

private theorem second_lower (hν : IsFreeBoundaryState b.value ν) (T : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R → ∀ x ∈ box (T * R),
      c * (mass ν R / (R : ℝ)^3) ≤ kernel ν x := by
  have : NonGaussian.IsBoundaryPhase b.value := ⟨b.state⟩
  obtain ⟨δ,A,hδ,hA,hq⟩ := (contact_bounds b hν).charge
  obtain ⟨L,c,_,hc,h⟩ := NonGaussian.Charge.kernel_lower_regular hν hδ hA T
  let K := 3 * (T * L)
  have ht : 0 < NonGaussian.Charge.axial ν K :=
    Shift.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.kernel_pos
      b hν _
  let d := min c (NonGaussian.Charge.axial ν K)
  have hd : 0 < d := lt_min hc ht
  refine ⟨d/27,by positivity,fun R hR x hx => ?_⟩
  have hm := mass_pos hν R
  have hv : 0 < ((box R).card : ℝ) := Nat.cast_pos.mpr (NonGaussian.Charge.Cube.card_pos _)
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hcard : ((box R).card : ℝ) ≤ 27 * (R : ℝ)^3 := by
    have hvol := Stiffness.Compact.box_card_le 1 hR
    norm_num at hvol
    exact hvol
  have hu : d/27 * (mass ν R / (R : ℝ)^3) ≤ d * (mass ν R / (box R).card) := by
    rw [show d/27 * (mass ν R / (R : ℝ)^3) =
      d * (mass ν R / (27 * (R : ℝ)^3)) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hm.le hv hcard) hd.le
  refine hu.trans ?_
  rcases le_total L R with hl|hl
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans
      (h R hl (hq R) x hx)
  have he := (div_le_one hv).mpr (NonGaussian.Charge.mass_le_card hν R)
  refine (mul_le_of_le_one_right hd.le he).trans ((min_le_right ..).trans
    (NonGaussian.Charge.kernel_axis_le hν ?_))
  exact (NonGaussian.Charge.Cube.l1_le hx).trans (Nat.mul_le_mul_left 3
    (Nat.mul_le_mul_left T hl))

/-- A joint comparison at every positive integer radius. Neither constant
depends on the radius, and the lower bound allows a fixed enlargement. -/
theorem density (hν : IsFreeBoundaryState b.value ν) (T : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
      (∀ x ∈ box (T * R),
        c * (boxSum ν R / (R : ℝ)^3) ≤ correlation ν x ∧
        c * (mass ν R / (R : ℝ)^3) ≤ kernel ν x) ∧
      ∀ (x : Site) (i : Fin 3), R ≤ (x i).natAbs →
        correlation ν x ≤ C * (boxSum ν R / (R : ℝ)^3) ∧
        kernel ν x ≤ C * (mass ν R / (R : ℝ)^3) := by
  have : NonGaussian.IsBoundaryPhase b.value := ⟨b.state⟩
  obtain ⟨c,hc,h⟩ := first_lower b hν T
  obtain ⟨d,hd,hd'⟩ := second_lower b hν T
  have hp := Critical.pointDecayConstant_pos
  refine ⟨min c d,max Critical.pointDecayConstant 125,lt_min hc hd,
    lt_max_of_lt_left hp,fun R hR => ?_⟩
  have hx : 0 < boxSum ν R := boxSum_pos hν _
  have hy := mass_pos hν R
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  refine ⟨fun x hmem => ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans
    (h R hR x hmem),(mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans
    (hd' R hR x hmem)⟩,fun x i hi => ?_⟩
  have ha := (NonGaussian.Threshold.twoPoint_le_axial hν x i).trans
    ((NonGaussian.Threshold.axial_antitone hν hi).trans (NonGaussian.Threshold.axial_upper hν hR))
  have hk := (NonGaussian.Charge.kernel_le_axial hν x i).trans
    ((NonGaussian.Charge.axial_antitone hν hi).trans (NonGaussian.Charge.axial_upper hν R))
  have hv : (R : ℝ)^3 ≤ (box R).card := by
    rw [PhaseDiagram.Pressure.box_card]
    exact_mod_cast Nat.pow_le_pow_left (show R ≤ 2*R+1 by omega) 3
  rw [mul_div_assoc] at ha
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (div_nonneg hx.le (by positivity))),
    hk.trans (mul_le_mul (le_max_right ..)
      (div_le_div_of_nonneg_left hy.le (by positivity) hv) (by positivity)
      (lt_max_of_lt_left hp).le)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band
