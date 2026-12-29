module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential agreement on a positive heat grid continues to every compact subset of the strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Set Filter Metric Real
open scoped Topology

variable {ι : Type*} {V : Filter ι} {r : ι → ℝ} {F G : ι → ℂ → ℂ}
    {U D E K : Set ℂ} {c : ℂ} {a b : ℝ}

theorem Grid.fast (hr : Tendsto r V atTop) (hu : IsOpen U) (hc : IsPreconnected U)
    (hs : Slow V r F U) (hf : ∀ᶠ i in V, DifferentiableOn ℂ (F i) U)
    {x : ℝ} (hx : 0 < x) (hxa : x < a) (hxU : (x:ℂ) ∈ U) (h : Grid V r F a)
    (hk : IsCompact K) (hku : K ⊆ U) : Fast V r F K := by
  obtain ⟨L,hL,hsub⟩ := Metric.isOpen_iff.mp hu x hxU
  obtain ⟨δ,hδ,he⟩ := h
  let α := min x (min (a-x) (min (exp (-32)*(L/2)) (δ/30)))
  have hα : 0 < α := lt_min hx (lt_min (sub_pos.mpr hxa) (lt_min (by positivity) (by positivity)))
  have haux : α ≤ x ∧ α ≤ a-x ∧ α ≤ exp (-32)*(L/2) ∧ α ≤ δ/30 := by
    simpa only [le_min_iff] using (show α ≤ min x (min (a-x) (min (exp (-32)*(L/2)) (δ/30)))
      from le_rfl)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := haux
  have hαL : α ≤ L/2 :=
    h₃.trans (mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (by norm_num)))
  refine Fast.propagate hr hu hc hs hf hxU (show 0 < α/4 by positivity) ?_ hk hku
  refine ⟨20*α,by positivity,?_⟩
  filter_upwards [he,hf,hs α hα,(hr.const_mul_atTop hα).eventually_ge_atTop 4,
    hr.eventually_gt_atTop 0] with i hi hd hb h4 hv z hz
  obtain ⟨k,n,hk,hn,hn',hkn,hdist,hmin,hmax⟩ :=
    grid_interval hv hα h₁ (by linarith : x+α ≤ a) h4
  let o : ℂ := (((k:ℝ)*(r i)⁻¹:ℝ):ℂ)
  let v : ℂ := (((r i)⁻¹:ℝ):ℂ)
  have hv₀ : v ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hv.ne')
  have hv₁ : ‖v‖ = (r i)⁻¹ := by
    rw [show v = (((r i)⁻¹:ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv)]
  have hmap : MapsTo (fun w => o+w) (closedBall 0 (L/2)) U := by
    intro w hw
    apply hsub
    rw [mem_ball]
    have ht : dist (o+w) o ≤ L/2 := by
      rw [dist_eq_norm,add_sub_cancel_left]
      simpa only [mem_closedBall,dist_zero_right] using hw
    have ho : dist o (x:ℂ) ≤ α/4 := hdist
    linarith only [dist_triangle (o+w) o (x:ℂ),ht,ho,hαL,hL]
  have hbound : ‖v‖*n ≤ exp (-32)*(L/2) := by rw [hv₁]; exact hmax.trans h₃
  have hp : DifferentiableOn ℂ (fun w => F i (o+w)) (closedBall 0 (L/2)) :=
    hd.comp ((differentiable_const o).add differentiable_id).differentiableOn hmap
  have hnode (j : ℕ) (hj : j ≤ n) : ‖F i (o + v*j)‖ ≤ exp (-30*(α*r i)) := by
    unfold o v
    rw [grid_node]
    refine (hi (k+j) (by omega) (hkn j hj)).trans (exp_le_exp.mpr ?_)
    nlinarith only [mul_le_mul_of_nonneg_right h₄ hv.le]
  have heval : ‖z-o‖ ≤ ‖v‖*n := by
    rw [hv₁]
    exact (grid_shift hdist hz).trans hmin
  have he := lattice_disk (half_pos hL) (by linarith only [h4]) hn hn' hv₀ hbound hp
    (fun w hw => hb _ (hmap hw)) hnode heval
  rw [add_sub_cancel,show -20*(α*r i) = -(20*α)*r i by ring] at he
  exact he

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
