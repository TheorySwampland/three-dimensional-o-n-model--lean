module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Growth
import Mathlib.Tactic.Linarith

/-! Quantitative power increase and inclusion of the contracted
disks. All inequalities use the chart coordinates of the readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Metric Real

def post (θ d u r : ℝ) := offset θ d r • unit u

variable {θ d r s : ℝ} {x : ℂ}

namespace Data

theorem norm (h : Data θ d r) (u : ℝ) : ‖post θ d u r‖ = offset θ d r := by
  rw [post,norm_smul,unit_norm,mul_one,Real.norm_of_nonneg (by linarith only [h.gap.1,h.turn.1])]

theorem travel (h : Data θ d r) (k : Data θ d s) (he : r < s) (u : ℝ) :
    dist (post θ d u r) (post θ d u s) ≤ (s-r)/1000 := by
  rw [post,post,dist_eq_norm,← sub_smul,norm_smul,unit_norm,mul_one,
    Real.norm_of_nonneg (h.small_movement k he).1]
  exact (h.small_movement k he).2

theorem motion (h : Data θ d r) (k : Data θ d s) (he : r < s)
    (hx : x ∈ ball 0 2) (u : ℝ) :
    power (post θ d u r) (size θ d r) x + (s-r)/100 ≤
      power (post θ d u s) (size θ d s) x := by
  have hd := (h.increase k he).1
  have hs := mul_le_mul hd (show 18/100 ≤ size θ d s + size θ d r
    by linarith only [h.range.1,k.range.1]) (by norm_num) (by linarith only [he,hd])
  have hl (v : ℝ) (hv : Data θ d v) : dist x (post θ d u v) ≤ 3 := by
    have ha := dist_triangle x 0 (post θ d u v)
    rw [dist_zero_left,hv.norm] at ha
    linarith only [ha,mem_ball.mp hx,hv.gap.2,hv.turn.2]
  have ht := dist_triangle x (post θ d u r) (post θ d u s)
  have hb := h.travel k he u
  have hm := mul_le_mul
    (show dist x (post θ d u s) - dist x (post θ d u r) ≤ (s-r)/1000 by linarith only [ht,hb])
    (add_le_add (hl _ k) (hl _ h)) (add_nonneg dist_nonneg dist_nonneg)
    (by linarith only [he])
  unfold power
  linarith only [hs,hm,he]

theorem contains (h : Data θ d r) (u : ℝ) : 0 ∈ cap (θ,r) d u := by
  rw [h.disk,mem_ball,dist_zero_left]
  change ‖post θ d u r‖ < _
  rw [h.norm]
  linarith only [h.gap.2,h.turn.2,h.range.1]

theorem contract (h : Data θ d r) {u : ℝ} (hx : x ∈ cap (θ,r) d u)
    {a : ℝ} (ha : a ∈ Icc 0 (1:ℝ)) : a • x ∈ cap (θ,r) d u := by
  have hc : Convex ℝ (cap (θ,r) d u) := by
    rw [h.disk]
    exact convex_ball _ _
  simpa using hc hx (h.contains u) ha.1 (sub_nonneg.mpr ha.2) (show a + (1-a) = 1 by linarith)

theorem mem (h : Data θ d r) (u : ℝ) :
    x ∈ cap (θ,r) d u ↔ 0 < power (post θ d u r) (size θ d r) x := by
  rw [h.disk,power_pos (by linarith only [h.range.1])]
  rfl

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
