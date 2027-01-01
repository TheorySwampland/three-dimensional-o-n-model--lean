module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Sector
import Mathlib.Tactic.Linarith

/-! The sign of a radial ray determines the meridian
frame and the relevant local sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Metric Biarc
open Terminal (face sign)
open Latitude (widths)
open Bow.Fan (Chart along across)

def OnRay (e : Bool) (p : ℝ → ℂ) (b : ℝ) :=
  ∀ r ∈ widths, ∃ k : ℝ, 2/25 ≤ k ∧ p r = sign e k • Fan.unit b

variable {θ d u β w l b r : ℝ} {g : Chart} {X Y : ℝ → Set ℂ}
    {p : ℝ → ℂ} {x : ℂ} {e : Bool}

theorem Pin.pose (h : Pin θ d u β w l g X Y p b) (he : OnRay e p b)
    (hr : r ∈ widths) (side : Bool) :
    (oriented e side d r b).base = scaled θ r (p r) := by
  obtain ⟨k,hk,hp⟩ := he r hr
  have hd := h.panel.scene.view hr
  rw [oriented_base]
  refine meridian_base hd e (stereo_unit _) ?_ (h.altitude hr) ?_
  · rw [(projected θ r b (p r)).2,hp,Fan.across_ray,sub_self,sin_zero,mul_zero,mul_zero]
  rw [(projected θ r b (p r)).1,hp,Fan.along_ray,sub_self,cos_zero,mul_one]
  have ht : 0 ≤ k := by linarith only [hk]
  cases e
  · change 0 ≤ -(factor θ r _ * -k)
    rw [mul_neg,neg_neg]
    exact mul_nonneg (factor_pos hd _).le ht
  exact mul_nonneg (factor_pos hd _).le ht

theorem Pin.front (h : Pin θ d u β w l g X Y p b) (he : OnRay true p b)
    (hr : r ∈ widths) (hx : dist x (p r) ≤ 4*l) :
    Sector (along x b) (across x b) u := by
  obtain ⟨k,hk,hp⟩ := he r hr
  rw [hp] at hx
  exact forward h.panel hk hx

theorem Pin.back (h : Pin θ d u β w l g X Y p b) (he : OnRay false p b)
    (hr : r ∈ widths) (hx : dist x (p r) ≤ 4*l) :
    Sector (-along x b) (-across x b) u := by
  obtain ⟨k,hk,hp⟩ := he r hr
  rw [hp] at hx
  exact backward h.panel hk hx

theorem Pin.chart (h : Pin θ d u β w l g X Y p b) (hr : r ∈ widths)
    (hx : ‖scaled θ r x-scaled θ r (p r)‖ < l) : dist x (p r) ≤ 4*l := by
  have hl : l ≤ 1/10 := by
    linarith only [h.panel.visible,h.panel.scene.angle.2,pi_lt_four]
  exact (near_chart h.panel.scene.base hr (h.unit hr) (hx.le.trans hl)).trans
    (by linarith only [hx])

theorem face_iff {A B : Set ℂ} (e : Bool) (he : x ∈ A ↔ x ∈ B) :
    x ∈ face e A A ↔ x ∈ face e B B := by
  cases e <;> simp only [face,Bool.false_eq_true,ite_false,ite_true,mem_compl_iff,he]

theorem Pin.shift (h : Pin θ d u β w l g X Y p b) (e : Bool) :
    |sign e d| ≤ 1/100 := by
  have ht := h.panel.scene.turn
  cases e <;> simp only [Terminal.sign,Bool.false_eq_true,ite_false,ite_true,abs_neg,
    abs_of_pos ht.1] <;> linarith only [ht.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
