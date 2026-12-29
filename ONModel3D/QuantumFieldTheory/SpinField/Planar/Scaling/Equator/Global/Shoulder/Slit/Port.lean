module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Ramp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Slit.Port
import Mathlib.Tactic.Linarith

/-! The signed ramp height changes by at most the displacement.
Near either end its zero set is a horizontal line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump

open Rim Rim.Slit

variable {s R W a b q d : ℝ} {A C T : Set ℂ}

theorem face_close {x y : ℂ} (hc : Close d x y) :
    |face s a b x - face s a b y| < d := by
  unfold face
  refine (abs_min_sub_min_le_max ..).trans_lt (max_lt ?_
    ((abs_max_sub_max_le_max ..).trans_lt (max_lt ?_ ?_)))
  · rw [sub_sub_sub_cancel_right]
    exact hc.2
  · rw [sub_sub_sub_cancel_right]
    exact hc.1
  rw [sub_sub_sub_cancel_right]
  exact hc.2

namespace Ramp

variable (h : Ramp s R W a b A C T)

include h

theorem left_chart (z : ℂ) (hz : Close (2*ρ*s) z ⟨0,a⟩) :
    (z ∈ C ↔ 0 < z.re) ∧ z ∉ A ∪ T := by
  have ht : 2*ρ*s < s/8 := by unfold ρ; linarith only [h.pos]
  have hx : |z.re-0| < 2*ρ*s := hz.1
  have hy : |z.im-a| < 2*ρ*s := hz.2
  have hh : face s a b z = z.im - a := by
    rw [face,max_eq_right (by linarith only [ht,(abs_lt.mp hx).2,(abs_lt.mp hy).1,h.pos]),
      min_eq_right (sub_le_sub_left h.drop _)]
  have hw : z.re < W := by linarith only [ht,(abs_lt.mp hx).2,h.width,h.pos]
  refine ⟨⟨fun h' => (h.walls z (.inr h')).1,
    fun h' => h.core z h' hw (by rw [hh]; exact (hy.trans ht).le)⟩,?_⟩
  rintro (ha|hy')
  · exact (h.high z ha).not_gt (hh.trans_lt ((le_abs_self _).trans_lt (hy.trans ht)))
  have hm := (h.ports z hy').1.trans (norm_bound _ _)
  change s/8 ≤ |z.re-0| + |z.im-a| at hm
  unfold ρ at hx hy
  linarith only [hm,hx,hy,h.pos]

theorem right_chart (z : ℂ) (hz : Close (2*ρ*s) z ⟨W,b⟩) :
    (z ∈ C ↔ z.re < W) ∧ z ∉ A ∪ T := by
  have ht : 2*ρ*s < s/8 := by unfold ρ; linarith only [h.pos]
  have hx : |z.re-W| < 2*ρ*s := hz.1
  have hy : |z.im-b| < 2*ρ*s := hz.2
  have hh : face s a b z = z.im - b := by
    rw [face,min_eq_left (le_max_of_le_left
      (by linarith only [ht,(abs_lt.mp hx).1,(abs_lt.mp hy).2,h.width,h.pos]))]
  have hw : 0 < z.re := by linarith only [ht,(abs_lt.mp hx).1,h.width,h.pos]
  refine ⟨⟨fun h' => (h.walls z (.inr h')).2,
    fun h' => h.core z hw h' (by rw [hh]; exact (hy.trans ht).le)⟩,?_⟩
  rintro (ha|hy')
  · exact (h.high z ha).not_gt (hh.trans_lt ((le_abs_self _).trans_lt (hy.trans ht)))
  have hm := (h.ports z hy').2.trans (norm_bound _ _)
  change s/8 ≤ |z.re-W| + |z.im-b| at hm
  unfold ρ at hx hy
  linarith only [hm,hx,hy,h.pos]

end Ramp
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
