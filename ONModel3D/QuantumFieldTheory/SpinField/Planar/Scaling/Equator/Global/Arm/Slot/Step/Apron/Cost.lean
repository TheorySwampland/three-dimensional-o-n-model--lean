module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Apron.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Apron.Charge
import Mathlib.Tactic.Linarith

/-! # One payment replaces the remaining width by its half

The rectangle at this scale may be enlarged to a graph band
because the buffer is already fixed everywhere else in the frame.
No estimates on conditioning outside that frame are required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Apron

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

variable {N L a c u : ℝ} {J Y : Set ℂ}

theorem Fit.cell_le (h : Fit N a c J Y) (hs : Submodular S) (he : ExteriorMonotone S)
    (hN : 0 < N) (ha : 0 < a) (hl : a/N ≤ 1/1024) :
    charge S (cell N a) J Y ≤ (board N a c).reading S := by
  refine frame_le hs he (window_cell ..) h.input h.output (window_graph ..)
    (fit_band hN ha hl) ?_ ?_ ?_ (by rw [zone_eq]; exact h.away)
  · intro z hz
    have hc := hz.1.1
    rw [zone_eq] at hc
    rw [h.cut z hc]
    have hu := hz.1.2
    change (board N a c).y z < (board N a c).graph ((board N a c).x z) at hu
    rw [graph_eq] at hu
    simpa only [Frame.y,board,rise,sub_zero] using hu
  · refine disjoint_left.mpr fun z hz hj => ?_
    have hc := hz.1.1
    rw [zone_eq] at hc
    have hu := hz.1.2
    change (board N a c).graph ((board N a c).x z) ≤ (board N a c).y z at hu
    rw [graph_eq] at hu
    simp only [Frame.y,board,rise,sub_zero] at hu
    exact not_lt_of_ge hu ((h.cut z hc).mp hj)
  refine disjoint_left.mpr fun z hz hj => ?_
  rw [h.cut z (cell_subset hN ha hl hz),roof,ite_eq_left hz.2.1] at hj
  exact not_lt_of_ge hz.2.2.1 hj

theorem Fit.step (h : Fit N a c J Y) (hs : Submodular S) (he : ExteriorMonotone S)
    (hN : 0 < N) (ha : 0 < a) (hl : a/N ≤ 1/1024) :
    charge S (W N a) J Y ≤ (board N a c).reading S +
      charge S (W N (a/2)) (J ∪ cell N a) Y := by
  have hl' : a/2/N ≤ 1/1024 :=
    (div_le_div_of_nonneg_right (half_le_self ha.le) hN.le).trans hl
  have hu := (window_cell N a).union (window_W N (a/2))
  have hd : Disjoint (cell N a ∪ W N (a/2)) Y :=
    h.away.symm.mono_left (union_subset (cell_subset hN ha hl)
      ((W_subset hN (half_pos ha) hl').trans (court_half ha)))
  refine (enlarge hs (window_W ..) hu h.input h.output (split_W hN ha) hd).trans ?_
  rw [chain_left S (window_cell ..) (window_W ..) h.input h.output]
  exact add_le_add (h.cell_le hs he hN ha hl) le_rfl

theorem terminal (h : Fit N a c J Y) (hb : SiteBound S b) (hN : 0 < N) (ha : 0 < a)
    {D : ℝ} (hD : a ≤ 3*D) :
    charge S (W N a) J Y ≤ 1440*b*D^2*(a/N) := by
  have hb' : 0 ≤ b := (abs_nonneg _).trans (hb 0 ∅)
  have hm : volume.real (W N a) ≤ 80*(3*D)^2*(a/N) :=
    (W_area hN ha).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hD 2) (by norm_num)) (by positivity))
  refine (charge_area hb (window_W ..) h.input h.output).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hm hb']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Apron
end
