module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Outward
import Mathlib.Tactic.Linarith

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian Filter MeasureTheory Peak.Wall
open Selection.Observation.Estimate.Discrete.Common.Stokes (normalized)
open Stress.Fixed.Construction.Response (mesh)
open Selection.Speed (spacing)
open Thermal.Dose.Transport (magnet magnet_pos spin spin_outward slack slack_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem fraction_unit (hν : IsFreeBoundaryState betaChi ν) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh (terminal t))).val *
        magnet ν (initial ρ t) ≤ C := by
  obtain ⟨B,hB,h⟩ := normalized hν
  refine ⟨max (B*(4/ρ)) (slack*B),(show 0 < B*(4/ρ) by positivity).trans_le (le_max_left ..),?_⟩
  filter_upwards [fraction_bounds hρ,tendsto_terminal.eventually_ge_atTop 1] with t hi hn
  obtain ⟨hi,hl,_⟩ := hi
  rcases le_total (initial ρ t) (terminal t) with he|he
  · refine (h (by omega : 1 ≤ initial ρ t) he).trans
      ((mul_le_mul_of_nonneg_left ?_ hB.le).trans (le_max_left ..))
    have hv : (spacing t).val * (terminal t:ℝ) ≤ 1 := by
      change Real.exp (-t) * (terminal t:ℝ) ≤ 1
      rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
      exact Nat.floor_le (Real.exp_pos _).le
    have hp : 0 < (initial ρ t:ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hp hρ]
    apply le_of_mul_le_mul_left _ (spacing t).property
    linarith only [mul_le_mul_of_nonneg_right hv hρ.le,hl]
  have hp := magnet_pos hν hn
  have hw := spin_outward hν hn hn he
  rw [spin,spin,min_self,min_eq_right he,div_self hp.ne',mul_one,mul_one] at hw
  have h₀ := h hn le_rfl
  rw [div_self (Nat.cast_pos.mpr hn : (0:ℝ) < terminal t).ne',mul_one] at h₀
  refine le_trans ?_ (le_max_right ..)
  refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp hw)
    (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh (terminal t))).property.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₀ slack_pos.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
