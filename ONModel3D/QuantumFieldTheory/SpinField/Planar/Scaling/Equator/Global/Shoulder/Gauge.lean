module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Payment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Parameters shared by the two wall comparisons and the floor comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

variable {m : Form} {K τ w L q ε : ℝ} {c : ℂ} {f : ℝ → ℝ} {X : Set ℂ}

def inset (K τ : ℝ) := τ/(100*(1+K))

structure Gauge (m : Form) (K τ w L q ε : ℝ) (c : ℂ) (f : ℝ → ℝ) (X : Set ℂ) : Prop where
  frame : Frame m K τ c w L f
  test : Test τ q c w L f X
  cap : ∀ x : ℝ, |f x - c.im| ≤ L
  slope : 0 ≤ K
  ratio : τ ∈ Ioc (0:ℝ) (1/32)
  thick : q ∈ Ioc (0:ℝ) (1/64)
  mesh : 4*q ≤ ε/200
  small : 2*ε ≤ τ

namespace Gauge

variable (h : Gauge m K τ w L q ε c f X)
include h

theorem pos : 0 < L := h.frame.pos

theorem step : 0 < ε := by
  linarith only [h.thick.1,h.mesh]

theorem gap : 0 < τ*L := mul_pos h.ratio.1 h.pos

theorem margin : 0 < inset K τ*ε*L := by
  have ht := h.ratio.1
  have hp := h.step
  have hL := h.pos
  have hK := h.slope
  unfold inset
  positivity

theorem length : inset K τ*ε*L ≤ τ*L := by
  have ht : 0 < τ := h.ratio.1
  have hu : inset K τ ≤ τ := by
    unfold inset
    exact div_le_self ht.le (by linarith only [h.slope])
  refine mul_le_mul_of_nonneg_right ?_ h.pos.le
  exact (mul_le_mul_of_nonneg_right hu h.step.le).trans
    (mul_le_of_le_one_right ht.le (by linarith only [h.small,h.ratio.2]))

end Gauge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
