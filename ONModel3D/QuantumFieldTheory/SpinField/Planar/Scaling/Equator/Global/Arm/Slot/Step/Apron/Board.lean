module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Apron.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Regular
import Mathlib.Tactic.Linarith

/-! # A central jump between horizontal margins

The rectangular addition fits into a fixed fraction of the local
frame. Both closed outer intervals of the graph are flat. The
height and thickness are controlled by the physical ratio a/N. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Apron

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

variable {N L a c u : ℝ} {J Y : Set ℂ}

def board (N a c : ℝ) : Frame where
  d := .west
  p := .north
  a := 3*a/4
  b := 0
  R := 3*a/8
  e := gap N a
  graph x := roof a c (x + 3*a/4)

theorem zone_eq (N a c : ℝ) : (board N a c).zone = court a := by
  ext z
  simp only [Frame.zone,Frame.x,Frame.y,board,along,rise,court,mem_ofPred_eq,
    abs_lt,sub_zero]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]
  rintro ⟨h₁,h₂,h₃,h₄⟩
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]

theorem graph_eq (N a c : ℝ) (z : ℂ) :
    (board N a c).graph ((board N a c).x z) = roof a c (-z.re) := by
  simp only [board,Frame.x,along,sub_add_cancel]

theorem window_graph (N a c : ℝ) : Measurable (board N a c).graph :=
  Measurable.ite (measurableSet_lt (measurable_id.add_const _) measurable_const)
    measurable_const measurable_const

theorem fit_band (hN : 0 < N) (ha : 0 < a) (hl : a/N ≤ 1/1024) :
    cell N a ⊆ (board N a c).band := by
  intro z hz
  refine ⟨by rw [zone_eq]; exact cell_subset hN ha hl hz,?_,?_⟩
  · simp only [board,Frame.x,along,abs_lt]
    constructor <;> linarith only [hz.1,hz.2.1,ha]
  rw [graph_eq,roof,ite_eq_left hz.2.1]
  simp only [Frame.y,board,rise,sub_zero,abs_of_nonneg hz.2.2.1]
  exact hz.2.2.2

theorem flat {I : Set ℝ} (F : Frame) {h : ℝ} (hh : 0 < h)
    (he : ∀ x ∈ I, HasDerivAt F.graph 0 x) : F.Margin I h where
  differentiable _ hx := (he _ hx).differentiableAt
  bound _ hx := by rw [(he _ hx).deriv,abs_zero]; exact zero_le_one
  lip _ hx _ hy := by
    rw [(he _ hx).deriv,(he _ hy).deriv,sub_self,abs_zero,zero_mul]
    positivity

theorem board_regular (hN : 0 < N) (ha : 0 < a) (hl : a/N ≤ 1/1024)
    (hc : c ∈ Icc 0 (4*gap N a)) : (board N a c).Regular (128*(a/N)) := by
  have hh : 0 < 128*(a/N) := by positivity
  refine ⟨by simp only [board]; positivity,gap_pos hN ha,?_,by linarith only [hl],
    window_graph ..,?_,flat _ hh ?_,flat _ hh ?_⟩
  · change 40*a^2/N ≤ 128*(a/N)*(3*a/8)
    rw [show 128*(a/N)*(3*a/8) = 48*a^2/N by ring]
    exact div_le_div_of_nonneg_right (by linarith only [sq_nonneg a]) hN.le
  · intro x _
    simp only [board,roof]
    split_ifs
    · rw [abs_zero]; positivity
    rw [abs_of_nonneg hc.1]
    linarith only [hc.2,gap_le hN ha hl,ha]
  · intro x hx
    change x ∈ Icc (-(2*(3*a/8))) (-(3*a/8)) at hx
    have ht : x < a - 3*a/4 := by linarith only [hx.2,ha]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with y hy
    exact ite_eq_left (lt_sub_iff_add_lt.mp hy)
  intro x hx
  change x ∈ Icc (3*a/8) (2*(3*a/8)) at hx
  have ht : a - 3*a/4 < x := by linarith only [hx.1,ha]
  refine (hasDerivAt_const x c).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with y hy
  exact ite_eq_right (not_lt_of_ge (sub_lt_iff_lt_add.mp hy).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Apron
end
