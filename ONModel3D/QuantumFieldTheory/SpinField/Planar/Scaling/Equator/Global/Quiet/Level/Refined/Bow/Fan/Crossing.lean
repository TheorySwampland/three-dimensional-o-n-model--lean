module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Notch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Guide
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Positive and negative intersections of a bisector with
the middle circle. The same size bounds hold in both directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Metric Real
open Latitude (belt widths)

structure Crossing (θ d t : ℝ) (k : ℝ → ℝ) : Prop where
  steady : Steady 20 k
  bound : ∀ r ∈ widths, 2/25 ≤ |k r|
  eq : ∀ r ∈ widths, k r ^ 2 - 2*offset θ d r*k r*cos t + offset θ d r ^ 2 = size θ d r ^ 2

variable {θ d t b r : ℝ} {k : ℝ → ℝ}

def plus (θ d b t r : ℝ) := exit θ d b (b+t) r
def minus (θ d b t r : ℝ) := -exit θ d b (b+t+π) r

theorem plus_crossing (ht : θ ∈ belt) (hd : d ∈ Ioc 0 (1/1000)) (b t : ℝ) :
    Crossing θ d t (plus θ d b t) := by
  refine ⟨steady_exit ht hd _ _,fun r hr =>
    ((Data.mk ht hd hr).ray_bounds ..).1.trans (le_abs_self _),?_⟩
  intro r hr
  have ha := congrArg (· ^ 2) ((Data.mk ht hd hr).ray b (b+t))
  rw [point,post,on_ray,add_sub_cancel_left] at ha
  unfold plus
  linarith only [ha]

theorem minus_crossing (ht : θ ∈ belt) (hd : d ∈ Ioc 0 (1/1000)) (b t : ℝ) :
    Crossing θ d t (minus θ d b t) := by
  constructor
  · intro r hr s hs
    rw [minus,minus,dist_neg_neg]
    exact steady_exit ht hd b (b+t+π) r hr s hs
  · intro r hr
    rw [minus,abs_neg]
    exact ((Data.mk ht hd hr).ray_bounds ..).1.trans (le_abs_self _)
  intro r hr
  have ha := congrArg (· ^ 2) ((Data.mk ht hd hr).ray b (b+t+π))
  rw [point,post,on_ray,show b+t+π-b = t+π by ring,cos_add_pi] at ha
  unfold minus
  linarith only [ha]

namespace Crossing

theorem ne (hk : Crossing θ d t k) (hr : r ∈ widths) : k r ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by norm_num) (hk.bound r hr))

theorem start (hk : Crossing θ d t k) (h : Data θ d r) (b : ℝ) :
    dist ((notch θ d b t k).start r) (post θ d b r) = size θ d r := by
  apply (sq_eq_sq₀ dist_nonneg (show 0 ≤ size θ d r by linarith only [h.range.1])).mp
  dsimp only [notch,post]
  rw [on_ray,show b-t-b = -t by ring,cos_neg]
  linarith only [hk.eq r h.radius]

theorem finish (hk : Crossing θ d t k) (h : Data θ d r) (b : ℝ) :
    dist ((notch θ d b t k).finish r) (post θ d b r) = size θ d r := by
  apply (sq_eq_sq₀ dist_nonneg (show 0 ≤ size θ d r by linarith only [h.range.1])).mp
  dsimp only [notch,post]
  rw [on_ray,add_sub_cancel_left]
  linarith only [hk.eq r h.radius]

theorem different (hk : Crossing θ d t k) (hr : r ∈ widths) (ht : t ∈ Ioc 0 (π/2)) (b : ℝ) :
    (notch θ d b t k).start r ≠ (notch θ d b t k).finish r := by
  intro he
  have hi := congrArg (fun y => across y b) he
  rw [start_across,finish_across] at hi
  exact (mul_ne_zero (hk.ne hr)
    (sin_pos_of_pos_of_lt_pi ht.1 (by linarith only [ht.2,pi_pos])).ne')
    (by linarith only [hi])

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
