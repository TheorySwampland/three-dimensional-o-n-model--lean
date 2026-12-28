module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Relative
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Critical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position
import Mathlib.Tactic.Linarith

/-! The true charge-two time unit and the ordinary endpoint mass
at criticality. No common limiting exponent is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum betaChi twoPoint)
open NonGaussian.Threshold (betaChi_pos free_at_chi boxSum_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.NearLeg (width)
open NonGaussian.Relative (duration)
open Collision.Fusion (A)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ}

def unit (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) :=
  (s:ℝ)^3 * amplitude ν s

theorem unit_pos (hν : IsFreeBoundaryState betaChi ν) {s : ℕ} (hs : 1 ≤ s) :
    0 < unit ν s := mul_pos (by positivity) (amplitude_pos hν _)

theorem regular (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ B : ℝ, 0 < B ∧ ∀ R, NonGaussian.Charge.Regular (boxSum ν) (3/2) B R := by
  obtain ⟨η,hη,c,hc,D,_,hg⟩ := Thermal.Length.Remote.growth ht
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  intro R r hr hrR
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  have he := Real.rpow_le_rpow_of_exponent_ge (div_pos hr' hR)
    ((div_le_one hR).mpr (Nat.cast_le.mpr hrR))
    (le_add_of_nonneg_right (le_min hη.le (by norm_num)) :
      (3:ℝ)/2 ≤ 3/2 + min η (1/2))
  exact (Window.Prediction.regular hν hc hg R r hr hrR).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (inv_pos.mpr hc).le)
      (boxSum_pos hν _).le)

theorem width_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, width ν (11/4) i ≤ C * amplitude ν (2^i) := by
  obtain ⟨B,hB,h⟩ := regular hν ht
  obtain ⟨C,hC,hc⟩ := Thermal.Length.Marked.Transfer.uniform
    (α := 1/2) (ρ := 11/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB
  let β : Thermal.Length.Band := ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩
  rw [free_unique hν free_at_chi] at h ⊢
  refine ⟨C,hC,fun i => ?_⟩
  have hu := h (2^i)
  rw [show (3:ℝ)/2 = 1+1/2 by norm_num] at hu
  exact (NonGaussian.Long.Range.dyadicWeight_le_weight _ _ _).trans
    ((NonGaussian.Long.Range.regular_iff_weight (by positivity)).mp (hc β i hu))

theorem duration_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i R, 2^i ≤ R → duration ν (11/4) i ≤ C * unit ν R := by
  obtain ⟨C,hC,h⟩ := width_bound hν ht
  refine ⟨C*8,by linarith only [hC],fun i R hi => ?_⟩
  let j := Nat.log 2 R + 1
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hi
  have hu : R < 2^j := Nat.lt_pow_succ_log_self (by decide) _
  have hij : i ≤ j := (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).le_iff_le.mp
    (hi.trans hu.le)
  have hl : (2:ℝ)^j ≤ 2 * R := by
    rw [show j = Nat.log 2 R + 1 from rfl,pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 hr.ne') zero_le_two
  refine (NonGaussian.Relative.duration_mono hν (by norm_num : (11:ℝ)/4 < 3) hij).trans ?_
  have hw := NonGaussian.NearLeg.width_pos hν (11/4) j
  have hm := (h j).trans (mul_le_mul_of_nonneg_left
    (NonGaussian.Qualification.amplitude_antitone hν hu.le) (zero_le_one.trans hC))
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hl 3) hm hw.le
    (by positivity)).trans_eq (by unfold unit; ring)

theorem endpoint (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R → ∀ x ∈ box (4*R), c * A ν R ≤ twoPoint ν x := by
  obtain ⟨B,hB,h⟩ := regular hν ht
  obtain ⟨c,hc,hh⟩ := Record.Axis.density_lower hν (by norm_num : (1:ℝ) ≤ 3/2) hB h 12
  refine ⟨c,hc,fun R hr x hx => (hh R hr).trans ?_⟩
  rw [show 12*R = 3*(4*R) by omega]
  exact NonGaussian.Charge.twoPoint_axis_le hν (NonGaussian.Charge.Cube.l1_le hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh
end
