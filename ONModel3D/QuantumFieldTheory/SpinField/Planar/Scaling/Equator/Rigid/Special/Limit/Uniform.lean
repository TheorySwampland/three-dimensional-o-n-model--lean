module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Fraction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! # Vanishing of the selected physical pair

Prediction on one sixteenth of the terminal cube controls the square
root of the raw two-point function. Only the selected direction needs
to be localized. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Peak.Wall (Table Template terminal initial tendsto_initial)
open Selection Selection.Observation.Estimate
open Discrete (Raw signal vector)
open Speed (spacing)
open MeasureTheory
open scoped Topology

variable {ν : Mesh.Grid.Law} {α κ ξ t₀ K : ℝ}
    {V : ℝ → Raw} {T : Template (signal V)}

theorem signal_raw (hν : IsFreeBoundaryState betaChi ν) (h : Table V T α κ ξ t₀ K)
    (j : Fin 3) (hj : ∀ s, T.X s = vector (spacing s) (V s) j)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hz : Tendsto (fun i => signal V (t i)) atTop (𝓝 0)) :
    Tendsto (raw ν V j ∘ t) atTop (𝓝 0) := by
  have hl (r : ℝ) (hr : 0 < r) : ∀ᶠ s in atTop,
      DependsOn (vector (spacing s) (V s) j) (box (initial r s) : Set Site) := by
    simpa only [← hj] using T.localize r hr
  have hp := h.fixed_fraction ht (shifts hν h ht hz) (1/16) (by norm_num) j hl
  obtain ⟨D,hD,hw⟩ := WallGate.heatedPinning Current.bounded_twist
  have hv := hp.const_mul D
  rw [mul_zero] at hv
  have hm : Tendsto (fun i => Shell.mirror ν (T.X (t i)) (terminal (t i))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
      (Eventually.of_forall fun _ => Shell.mirror_nonneg ..) ?_
    have hr : (0:ℝ) < 1/16 := by norm_num
    filter_upwards [ht.eventually T.bounded,ht.eventually (T.localize _ hr),
      (tendsto_initial hr |>.comp ht).eventually_gt_atTop 0] with i hb hx hi
    have hs : 8 * initial (1/16) (t i) < terminal (t i) := by
      have h₁ : (initial (1/16) (t i):ℝ) ≤ 1/16 * (terminal (t i):ℝ) :=
        Nat.floor_le (by positivity)
      have h₂ : 0 < (initial (1/16) (t i):ℝ) := Nat.cast_pos.mpr hi
      exact_mod_cast (show (8:ℝ) * initial (1/16) (t i) < terminal (t i) by linarith)
    refine (Shell.mirror_le_prediction_bounded hν hi hD
      (hw betaChi Threshold.betaChi_pos.le le_rfl _ hi).1 hb hx hs).trans_eq ?_
    rw [hj,Function.comp_apply]
  have hw' := hm.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hw'
  exact hw'.congr' ((ht.eventually (raw_eq hν h j hj)).mono fun _ hi => hi.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
