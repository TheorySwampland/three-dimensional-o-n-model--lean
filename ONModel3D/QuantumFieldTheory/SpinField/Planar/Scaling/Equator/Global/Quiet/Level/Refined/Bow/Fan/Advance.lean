module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The crossing point advances strictly and at a bounded rate
when the angular radius grows. Its direction remains fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Metric Real Set
open Latitude (belt widths)

variable {θ d r s : ℝ}

namespace Data

theorem along (h : Data θ d s) (u v b : ℝ) :
    power (post θ d u s) (size θ d s) (b • unit v) =
      (exit θ d u v s - b) * (exit θ d u v s + b - 2*offset θ d s*cos (v-u)) := by
  have he := congrArg (· ^ 2) (h.ray u v)
  rw [point,post,on_ray] at he
  rw [power,post,on_ray,← he]
  ring

theorem motion_upper (h : Data θ d r) (k : Data θ d s) (he : r < s) (u v : ℝ) :
    power (post θ d u s) (size θ d s) (point θ d u v r) ≤ 2*(s-r) := by
  let x := point θ d u v r
  have hx : dist x (post θ d u r) = size θ d r := h.ray u v
  have hl := dist_triangle x (post θ d u r) (post θ d u s)
  have hu := dist_triangle x (post θ d u s) (post θ d u r)
  rw [dist_comm (post θ d u s)] at hu
  have ht := h.travel k he u
  have hr : dist x (post θ d u s) ≤ 1 := by
    linarith only [hl,ht,hx,h.range.2,h.radius.1,k.radius.2]
  have hp := mul_le_mul (h.increase k he).2 (add_le_add k.range.2 h.range.2)
    (by linarith only [h.range.1,k.range.1]) (sub_nonneg.mpr he.le)
  have hq := mul_le_mul (show size θ d r - dist x (post θ d u s) ≤ (s-r)/1000 by
    linarith only [ht,hu,hx]) (add_le_add h.range.2 hr)
    (add_nonneg (by linarith only [h.range.1]) dist_nonneg) (by linarith only [he])
  change size θ d s ^ 2 - dist x (post θ d u s)^2 ≤ _
  linarith only [he,hp,hq]

theorem advance (h : Data θ d r) (k : Data θ d s) (he : r < s) (u v : ℝ) :
    exit θ d u v s - exit θ d u v r ∈ Ioc 0 (20*(s-r)) := by
  have ho : point θ d u v r ∈ ball 0 2 :=
    mem_ball_zero_iff.mpr ((h.point_norm u v).trans_lt
      ((h.ray_bounds u v).2.trans_lt (by norm_num)))
  have ht := h.motion k he ho u
  rw [power,h.ray,sub_self,zero_add,point,k.along] at ht
  have hu := h.motion_upper k he u v
  rw [point,k.along] at hu
  have hh : 1/10 ≤ exit θ d u v s + exit θ d u v r - 2*offset θ d s*cos (v-u) := by
    linarith only [(h.ray_bounds u v).1,(k.ray_bounds u v).1,k.offset_bounds.2,
      mul_le_of_le_one_right k.offset_bounds.1.le (cos_le_one (v-u))]
  have hp : 0 < exit θ d u v s - exit θ d u v r :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by linarith only [he]) ht) (by linarith only [hh])
  exact ⟨hp,by linarith only [hu,mul_le_mul_of_nonneg_left hh hp.le]⟩

end Data

theorem steady_exit (ht : θ ∈ belt) (hd : d ∈ Ioc (0:ℝ) (1/1000)) (u v : ℝ) :
    Steady 20 (exit θ d u v) := by
  intro r hr s hs
  have h : Data θ d r := ⟨ht,hd,hr⟩
  have k : Data θ d s := ⟨ht,hd,hs⟩
  rw [Real.dist_eq]
  rcases lt_trichotomy r s with he|he|he
  · obtain ⟨hl,hu⟩ := h.advance k he u v
    rw [abs_of_neg (sub_neg.mpr he),abs_of_neg (show exit θ d u v r-exit θ d u v s < 0 by
      linarith only [hl])]
    linarith only [hu]
  · simp [he]
  obtain ⟨hl,hu⟩ := k.advance h he u v
  rwa [abs_of_pos hl,abs_of_pos (sub_pos.mpr he)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
