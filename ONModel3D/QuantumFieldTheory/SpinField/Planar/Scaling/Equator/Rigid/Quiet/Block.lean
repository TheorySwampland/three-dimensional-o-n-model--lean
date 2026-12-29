module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! A large terminal signal persists back through a fixed logarithmic
interval. The free prediction comparison changes the box while the
report estimate changes the tensor. Both use the original spin state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

open Critical NonGaussian Filter Stress.Fixed
open Peak.Wall (Table Template terminal initial tendsto_terminal physical_window)
open Selection.Speed (spacing error)
open Selection.Observation.Estimate.Discrete (signal signal_nonneg Raw vector)
open Selection.Observation.Estimate.Single (prediction_compare)
open scoped Topology

variable {V : ℝ → Raw} {T : Template (signal V)} {α κ ξ t₀ K : ℝ}

private theorem radius_le {s t L : ℝ} (hL : t-s ≤ L) :
    initial (Real.exp (-L)) t ≤ terminal s := by
  apply Nat.floor_mono
  have ht : (terminal t:ℝ) ≤ Real.exp t := Nat.floor_le (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

theorem block (h : Table V T α κ ξ t₀ K) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ s : ℝ, s ≤ t → t-s ≤ L →
      signal V t ≤ C * (signal V s + error (ξ/2) t) := by
  obtain ⟨H,hH,hpin⟩ := Thermal.Exclusion.Wall.Prediction.pin Current.bounded_twist
  have hw := physical_window h.alpha h.kappa (half_pos h.power) (half_lt_self h.power)
    h.unit h.room h.compare h.bounded L
  refine ⟨T.A * (H * Real.exp L ^ 4),mul_pos T.pos (by positivity),?_⟩
  filter_upwards [T.read,T.bounded,T.localize _ (Real.exp_pos (-L)),hw,
    eventually_ge_atTop L] with t hr hb hs hp ht s hst hL
  have hz : 0 ≤ s := by linarith
  have h₁ : 1 ≤ terminal s := Nat.le_floor (by simpa using Real.one_le_exp_iff.mpr hz)
  have h₂ : terminal s ≤ terminal t := Nat.floor_mono (Real.exp_le_exp.mpr hst)
  have hf := prediction_compare hH hpin h₁ h₂ hb
    (hs.mono (fun _ hx => mem_box_norm.mpr ((mem_box_norm.mp hx).trans
      (Nat.cast_le.mpr (radius_le hL)))))
  obtain ⟨j,hj⟩ := h.component t
  rw [hj] at hr hf
  have hh : |s-t| ≤ L := by rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]
  refine hr.trans ((mul_le_mul_of_nonneg_left hf T.pos.le).trans ?_)
  rw [mul_assoc T.A,mul_assoc H]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((hp s hh j).trans ?_) hH.le) T.pos.le
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr hL) _) (add_nonneg (signal_nonneg ..) (Selection.Speed.error_pos ..).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet
