module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Axis
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube

/-! The two orientations give conjugate integrands. At a displacement
in the n-th dyadic shell the maximum norm controls the upper axial
value, and the one-norm puts the lower value within three more shells. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent

open NonGaussian Scaling.Collision MeasureTheory StatisticalMechanics.PhaseDiagram
open Qualification (amplitude amplitude_pos)
open Growth.History (charge)
open scoped ComplexConjugate

theorem secondCorrelation_eq (ν : State) (y : Site) :
    secondCorrelation ν y = Charge.kernel ν y := by
  unfold secondCorrelation Charge.kernel
  apply integral_congr_ae
  filter_upwards with σ
  rw [Growth.phase_eq, Growth.phase_eq, XY.re, div_pow, div_eq_mul_inv, Circle.coe_mul,
    Circle.coe_inv_eq_conj, Circle.coe_pow, Circle.coe_pow, ← Complex.conj_re
      ((XY.point (σ y) : ℂ) ^ 2 * _)]
  rw [map_mul, starRingEnd_self_apply, mul_comm]

namespace Axis

variable {ν : State} {y : Site}

theorem direction (hν : IsFreeBoundaryState betaChi ν) {n : ℕ}
    (hl : (2 : ℝ)^n ≤ ‖y‖) (hu : ‖y‖ ≤ (2 : ℝ)^(n+1)) :
    amplitude ν (2^(n+3)) ^ 2 ≤ secondCorrelation ν y ∧
      secondCorrelation ν y ≤ amplitude ν (2^n) ^ 2 := by
  have hbox : y ∈ box (2^(n+1)) := Critical.mem_box_norm.mpr (by simpa using hu)
  have hsum : (∑ i, (y i).natAbs) ≤ 2^(n+3) := by
    refine (Charge.Cube.l1_le hbox).trans ?_
    rw [show n+3 = n+1+2 by omega, pow_add _ (n+1) 2]
    omega
  let m := Finset.univ.sup fun i => (y i).natAbs
  have hmax : ‖y‖ ≤ (m : ℝ) := by
    refine Critical.mem_box_norm.mp ((Pressure.box_mem_iff _ _).mpr fun i => ?_)
    have hm : (y i).natAbs ≤ m :=
      Finset.le_sup (f := fun j => (y j).natAbs) (Finset.mem_univ i)
    omega
  have hr : 2^n ≤ m := by exact_mod_cast hl.trans hmax
  rw [secondCorrelation_eq]
  simp only [amplitude, Real.sq_sqrt (Charge.axial_nonneg hν _)]
  exact ⟨(Charge.axial_antitone hν hsum).trans (Charge.kernel_bounds hν y).1,
    (Charge.kernel_bounds hν y).2.trans (Charge.axial_antitone hν hr)⟩

theorem bracket (hν : IsFreeBoundaryState betaChi ν) (hy : 1 ≤ ‖y‖) :
    ∃ n : ℕ, (n : ℝ) ≤ Real.logb 2 ‖y‖ ∧ Real.logb 2 ‖y‖ ≤ n + 1 ∧
      2 * charge ν (n+3) ≤ Real.logb 2 (secondCorrelation ν y) ∧
      Real.logb 2 (secondCorrelation ν y) ≤ 2 * charge ν n := by
  have hb : (1 : ℝ) < 2 := one_lt_two
  have hp := zero_lt_one.trans_le hy
  let n := ⌊Real.logb 2 ‖y‖⌋₊
  have hl : (n : ℝ) ≤ Real.logb 2 ‖y‖ := Nat.floor_le (Real.logb_nonneg hb hy)
  have hu : Real.logb 2 ‖y‖ ≤ n + 1 := (Nat.lt_floor_add_one _).le
  refine ⟨n,hl,hu,?_⟩
  have h₁ : (2 : ℝ)^n ≤ ‖y‖ := by
    simpa only [Real.rpow_natCast] using (Real.le_logb_iff_rpow_le hb hp).mp hl
  have h₂ : ‖y‖ ≤ (2 : ℝ)^(n+1) := by
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    exact (Real.logb_le_iff_le_rpow hb hp).mp hu
  obtain ⟨ha,hb'⟩ := direction hν h₁ h₂
  have hpos := sq_pos_of_pos (amplitude_pos hν (2^(n+3)))
  have h₃ := Real.logb_le_logb_of_le hb hpos ha
  have h₄ := Real.logb_le_logb_of_le hb (hpos.trans_le ha) hb'
  rw [Real.logb_pow, Nat.cast_two] at h₃ h₄
  exact ⟨h₃,h₄⟩

end Axis
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent
