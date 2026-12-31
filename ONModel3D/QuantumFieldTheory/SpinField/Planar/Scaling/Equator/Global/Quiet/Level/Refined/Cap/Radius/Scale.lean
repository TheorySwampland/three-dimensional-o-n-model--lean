module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At auxiliary radius t the chart is pulled back by a dilation
of factor 1+t about the centre of the moving disk. Its preimage
strictly shrinks even for an eccentric chart. The preimage radius
of the moving disk strictly increases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Radius

open Set Metric

variable {c p z : ℂ} {r s t R : ℝ}

def move (c : ℂ) (t : ℝ) (z : ℂ) := (1+t) • z + c

theorem move_eq (c : ℂ) (ht : 0 < t) :
    move c t = ⇑(zoom c (by positivity : 0 < 1+t)) := rfl

theorem move_disk (c : ℂ) (ht : 0 < t) (r : ℝ) :
    move c t ⁻¹' ball c r = ball 0 (r/(1+t)) := zoom_ball c (by positivity : 0 < 1+t) r

theorem move_fixed (c p : ℂ) (ht : 0 < t) (R : ℝ) :
    move c t ⁻¹' ball p R = ball ((1+t)⁻¹ • (p-c)) (R/(1+t)) := by
  rw [move_eq c ht,zoom_eq]
  refine Rim.chart_ball (by positivity) ?_ R
  simp only [Rim.chart,Corner.Chart.placePlane,rotation_apply,Circle.coe_one,one_mul,
    smul_inv_smul₀ (by positivity : (1+t) ≠ 0),sub_add_cancel]

theorem fixed_strict (hp : dist c p < R) (hs : 0 < s) (ht : s < t) :
    closure (move c t ⁻¹' ball p R) ⊆ move c s ⁻¹' ball p R := by
  intro z hz
  have h : Continuous (move c t) := by unfold move; fun_prop
  have hm := mem_closedBall_iff_norm.mp (closure_ball_subset_closedBall
    (h.closure_preimage_subset (ball p R) hz))
  have he : (1+s) • (move c t z - p) + (t-s) • (c-p) = (1+t) • (move c s z - p) := by
    simp only [move,Complex.real_smul]
    push_cast
    ring
  have hn := norm_add_le ((1+s) • (move c t z - p)) ((t-s) • (c-p))
  rw [he,norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1+t),
    Real.norm_of_nonneg (by linarith : 0 ≤ 1+s),Real.norm_of_nonneg (by linarith : 0 ≤ t-s)] at hn
  rw [dist_eq_norm] at hp
  rw [mem_preimage,mem_ball_iff_norm]
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ 1+t)
  linarith only [hn,mul_lt_mul_of_pos_left hp (sub_pos.mpr ht),
    mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1+s)]

theorem moving_strict (c : ℂ) (hs : 0 < s) (ht : s < t) :
    closure (move c s ⁻¹' ball c s) ⊆ move c t ⁻¹' ball c t := by
  rw [move_disk c hs,move_disk c (hs.trans ht)]
  exact closure_ball_subset_closedBall.trans (closedBall_subset_ball
    ((div_lt_div_iff₀ (by positivity) (by linarith : 0 < 1+t)).mpr (by linarith only [ht])))

theorem room (hr : 0 < r) (hd : r + dist c p < R) :
    (ball p R \ closure (ball c r)).Nonempty := by
  obtain ⟨s,hs,hb⟩ := exists_between (show r < R-dist c p by linarith only [hd])
  have he : dist ((s:ℂ)+c) c = s := by
    rw [dist_eq_norm,add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (hr.trans hs)]
  refine ⟨(s:ℂ)+c,mem_ball.mpr ?_,fun h => ?_⟩
  · linarith only [dist_triangle ((s:ℂ)+c) c p,he,hb]
  exact hs.not_ge (he ▸ mem_closedBall.mp (closure_ball_subset_closedBall h))

theorem pull_nonempty {A : Set ℂ} (c : ℂ) (ht : 0 < t) (h : A.Nonempty) :
    (move c t ⁻¹' A).Nonempty := by
  rw [move_eq c ht]
  obtain ⟨z,hz⟩ := h
  exact ⟨(zoom c (by positivity : 0 < 1+t)).symm z,by rw [mem_preimage,Homeomorph.apply_symm_apply]; exact hz⟩

theorem pull_diff (c : ℂ) (ht : 0 < t) (A E : Set ℂ) :
    move c t ⁻¹' (A \ closure E) = (move c t ⁻¹' A) \ closure (move c t ⁻¹' E) := by
  rw [move_eq c ht,preimage_sdiff,Homeomorph.preimage_closure]

theorem strict_difference {A B E F : Set ℂ} (ho : IsOpen E) (ha : closure A ⊆ B)
    (hf : closure F ⊆ E) : closure (A \ closure E) ⊆ B \ closure F := by
  have h : closure (A \ closure E) ⊆ Eᶜ :=
    closure_minimal (fun _ hz he => hz.2 (subset_closure he)) ho.isClosed_compl
  exact fun _ hz => ⟨ha (closure_mono sdiff_subset hz),fun he => h hz (hf he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Radius
end
