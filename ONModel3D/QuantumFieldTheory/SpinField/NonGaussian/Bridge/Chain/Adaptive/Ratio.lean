module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Box.Result

/-! The units at a record scale against the units at smaller dyadic scales. The
axial value is at most a multiple of the box density, the box density grows at
most like the inverse volume, and at a record scale the box density is a multiple
of the axial value. The width grows at most like a power ρ of the inverse scale
when the amplitude is regular. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open StatisticalMechanics.PhaseDiagram
open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial boxDensity)
open Critical (pointDecayConstant pointDecayConstant_pos)
open NearLeg (width budget)
open Qualification (amplitude)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ C c : ℝ} {v j : ℕ}

/-- The axial value at a dyadic distance is at most a multiple of the box density there. -/
theorem axial_density (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) :
    axial ν (2^j) ≤ pointDecayConstant * boxDensity ν (2^j) := by
  have hn : ‖(Pi.single 0 (((2^j:ℕ):ℤ)) : Site)‖ = ((2^j:ℕ):ℝ) := by
    rw [Pi.norm_single,Int.norm_natCast]
  have h := QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.twoPoint_le_density hν (v := 2^j) (M := 1)
    (x := Pi.single 0 (((2^j:ℕ):ℤ))) (by positivity) one_pos (by rw [hn]; simp)
  simpa only [axial,Nat.cast_one,one_pow,mul_one] using h

/-- The box density at a smaller dyadic scale. -/
theorem density_ratio (hν : IsFreeBoundaryState betaChi ν) (hj : j ≤ v) :
    boxDensity ν (2^j) ≤ ((2:ℝ)^v/2^j)^3 * boxDensity ν (2^v) := by
  have hm := QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.boxSum_mono hν (Nat.pow_le_pow_right (n := 2) (by norm_num) hj)
  unfold boxDensity
  push_cast
  have hp : (0:ℝ) < ((2:ℝ)^j)^3 := by positivity
  have hq : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  rw [div_pow,div_mul_div_comm,mul_comm (((2:ℝ)^v)^3),← div_mul_div_comm,
    div_self hq.ne',mul_one]
  exact div_le_div_of_nonneg_right hm hp.le

/-- At a record scale the box density is a multiple of the axial value. -/
theorem density_top (hc0 : 0 < c) (hc : c * (boxSum ν (2^v) / (2:ℝ)^(3*v)) ≤ axial ν (2^v)) :
    boxDensity ν (2^v) ≤ c⁻¹ * axial ν (2^v) := by
  unfold boxDensity
  rw [le_inv_mul_iff₀ hc0]
  push_cast
  rwa [← pow_mul,mul_comm v 3]

/-- The axial value at a smaller dyadic scale, against the axial value at a record scale. -/
theorem axial_ratio (hν : IsFreeBoundaryState betaChi ν) (hc0 : 0 < c)
    (hc : c * (boxSum ν (2^v) / (2:ℝ)^(3*v)) ≤ axial ν (2^v)) (hj : j ≤ v) :
    axial ν (2^j) ≤ pointDecayConstant * c⁻¹ * ((2:ℝ)^v/2^j)^3 * axial ν (2^v) := by
  have hK := pointDecayConstant_pos
  refine (axial_density hν j).trans ?_
  calc pointDecayConstant * boxDensity ν (2^j)
      ≤ pointDecayConstant * (((2:ℝ)^v/2^j)^3 * (c⁻¹ * axial ν (2^v))) :=
        mul_le_mul_of_nonneg_left ((density_ratio hν hj).trans
          (mul_le_mul_of_nonneg_left (density_top hc0 hc) (by positivity))) hK.le
    _ = _ := by ring

/-- The box density is at least the axial value at six times the scale. -/
theorem axial_six (hν : IsFreeBoundaryState betaChi ν) {l : ℕ} (hl : 0 < l) :
    axial ν (6*l) ≤ boxDensity ν l := by
  unfold boxDensity boxSum
  rw [le_div_iff₀ (by positivity)]
  have hs : ∑ _x ∈ box l, axial ν (6*l) ≤ ∑ x ∈ box l, twoPoint ν x :=
    Finset.sum_le_sum fun x hx => by
      have := Prediction.inner_lower hν (o := 0) (r := l) (x := 0) (y := x)
        (by rw [sub_zero,Pressure.box_mem_iff]; intro i; simp) (by rwa [sub_zero])
      rwa [sub_zero] at this
  rw [Finset.sum_const,nsmul_eq_mul,Pressure.box_card] at hs
  refine le_trans ?_ hs
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.axial_nonneg hν _)
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) 3

/-- The box density at a smaller scale is at least the axial value at the record scale. -/
theorem density_lower (hν : IsFreeBoundaryState betaChi ν) (h : 6 * 2^j ≤ 2^v) :
    axial ν (2^v) ≤ boxDensity ν (2^j) :=
  (QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.axial_antitone hν h).trans (axial_six hν (by positivity))

/-- The width at a smaller dyadic scale, for a regular amplitude. -/
theorem width_ratio (hR : Charge.Regular (amplitude ν) (-ρ) C (2^v)) (hj : j ≤ v) :
    width ν ρ j ≤ C * ((2:ℝ)^v/2^j)^ρ * amplitude ν (2^v) := by
  have h₁ := NearLeg.budget_mono ν ρ hj
  have h₂ := NearLeg.budget_regular hR
  have hp : (0:ℝ) < ((2:ℝ)^j)^ρ := by positivity
  have he : width ν ρ j = budget ν ρ j / ((2:ℝ)^j)^ρ := by
    unfold budget
    field_simp
  rw [he,div_le_iff₀ hp,Real.div_rpow (by positivity) (by positivity)]
  calc budget ν ρ j ≤ C * (((2:ℝ)^v)^ρ * amplitude ν (2^v)) := h₁.trans h₂
    _ = C * (((2:ℝ)^v)^ρ / ((2:ℝ)^j)^ρ) * amplitude ν (2^v) * ((2:ℝ)^j)^ρ := by
      field_simp

theorem amplitude_width (j : ℕ) : amplitude ν (2^j) ≤ width ν ρ j :=
  Long.Range.self_le_dyadicWeight _ _ _

theorem amplitude_anti (hν : IsFreeBoundaryState betaChi ν) {l L : ℕ} (h : l ≤ L) :
    amplitude ν L ≤ amplitude ν l :=
  Real.sqrt_le_sqrt (Charge.axial_antitone hν h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
