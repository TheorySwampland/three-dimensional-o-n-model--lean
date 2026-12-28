module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Ready
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Background
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube

/-! A lower estimate at the inner radius. Only one radius needs
the susceptibility record condition. Exterior deletion is paid by
the factor separating the radius from the edge of the intact cube. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical
open Critical.Drop (axial)
open NonGaussian (betaChi)
open Weak (level level_sq)

variable {A c : ℝ} {t L : ℕ}

def Inner (β c : ℝ) (t : ℕ) : Prop :=
  ∀ v ∈ box (6*t), c * level β t ^ 2 ≤ spinTwoPoint (XY.freeState β) v

theorem peak :
    ∃ c > (0:ℝ), ∀ β : Band, ∀ i : ℕ, Weak.Peak β i → Inner β c (2^i) := by
  obtain ⟨c,hc,h⟩ := Weak.Peak.enlarged 6
  refine ⟨c,hc,fun β i hi v hv => ?_⟩
  rw [level_sq (in_band β.property)]
  exact h β i hi v hv

theorem inner_of_regular (hA : 0 < A) :
    ∃ c > (0:ℝ), ∃ T : ℕ, 1 ≤ T ∧ ∀ β : Band, ∀ t : ℕ, T ≤ t →
      NonGaussian.Charge.Regular (X β) 1 A t → Inner β c t := by
  obtain ⟨T,c,hT,hc,h⟩ := Record.Axis.restricted_multiple 18 (p := 1) le_rfl hA
  refine ⟨c,hc,T,hT,fun β t ht hr v hv => ?_⟩
  have hb := in_band β.property
  rw [level_sq hb]
  refine (h (free_regular hb) ht hr).trans ((Return.Active.band β).magnetic_order.axis_le ?_)
  exact (NonGaussian.Charge.Cube.l1_le hv).trans (by omega)

theorem enlargement (hc : 0 < c) :
    ∃ L₀ : ℕ, 6 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ β : Band, ∀ t : ℕ, 1 ≤ t →
      12 * axial (XY.freeState β) (L*t) ≤ c/2 * level β t ^ 2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (12 * pointDecayConstant * slidingConstant / (c/2))
  refine ⟨max 6 n,le_max_left ..,fun L hL β t ht => ?_⟩
  have hL' : 1 ≤ L := by omega
  have hb := in_band β.property
  have hp := pointDecayConstant_pos
  have hz : 12 * pointDecayConstant * slidingConstant ≤ c/2 * L := by
    rw [mul_comm (c/2)]
    exact (div_le_iff₀ (half_pos hc)).mp (hn.le.trans (Nat.cast_le.mpr ((le_max_right ..).trans hL)))
  have ha := Record.Axis.regular_upper (free_regular hb)
    (one_le_mul_of_one_le_of_one_le hL' ht)
  have hd := Ratio.Mark.density_slide (Return.Active.band β) ht hL'
  rw [level_sq hb]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hL' : (0:ℝ) < _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha
    (by norm_num : (0:ℝ) ≤ 12)) (Nat.cast_nonneg L)).trans ?_
  rw [mul_left_comm (L:ℝ), mul_left_comm (L:ℝ) pointDecayConstant, ← mul_assoc 12]
  refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 12*pointDecayConstant)).trans ?_
  rw [← mul_assoc,mul_left_comm (L:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hz (div_nonneg (positive hb t).le (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
