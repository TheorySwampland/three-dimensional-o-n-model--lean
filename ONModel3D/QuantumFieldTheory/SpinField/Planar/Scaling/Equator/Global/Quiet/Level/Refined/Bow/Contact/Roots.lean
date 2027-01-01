module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The positive and negative radial roots relative to the
middle meridian have equal discriminants. Their sum and difference
control the positions of all three reference centres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact

open Metric Set Real
open Bow.Fan (front back size offset Data)
open Latitude (widths)

variable {θ d u β w l r : ℝ}

theorem root_pos (hr : Data θ d r) (b u : ℝ) :
    front θ d b u r ^ 2 - 2*front θ d b u r*offset θ d r*cos u +
      offset θ d r ^ 2 = Fan.size θ d r ^ 2 := by
  have he := Fan.front_eq hr b u
  rw [Fan.score,Fan.power,Fan.post,Fan.on_ray,
    show b-(b+u) = -u by ring,cos_neg] at he
  linarith only [he]

theorem root_neg (hr : Data θ d r) (b u : ℝ) :
    back θ d b u r ^ 2 + 2*back θ d b u r*offset θ d r*cos u +
      offset θ d r ^ 2 = Fan.size θ d r ^ 2 := by
  have he := Fan.back_eq hr b u
  rw [Fan.score,Fan.power,Fan.post,Fan.on_ray,
    show b-(b+u) = -u by ring,cos_neg] at he
  linarith only [he]

theorem center (hr : Data θ d r) (b u : ℝ) :
    (front θ d b u r - back θ d b u r)/2 = offset θ d r * cos u := by
  have hf : 0 < front θ d b u r := hr.exit_pos ..
  have hb : 0 < back θ d b u r := hr.exit_pos ..
  apply mul_right_cancel₀ (add_pos hf hb).ne'
  linarith only [root_pos hr b u,root_neg hr b u]

theorem root_sum (hr : Data θ d r) (b : ℝ) :
    front θ d b 0 r = Fan.size θ d r + offset θ d r ∧
    back θ d b 0 r = Fan.size θ d r - offset θ d r := by
  have ha := root_pos hr b 0
  have hb := root_neg hr b 0
  rw [cos_zero] at ha hb
  have hh : 0 ≤ Fan.size θ d r := by linarith only [hr.range.1]
  have hf : 0 ≤ front θ d b 0 r - offset θ d r := by
    unfold front
    linarith only [(hr.ray_bounds (b+0) b).1,hr.offset_bounds.2]
  have hg : 0 ≤ back θ d b 0 r + offset θ d r :=
    add_nonneg (hr.exit_pos ..).le hr.offset_bounds.1.le
  exact ⟨by linarith only [(sq_eq_sq₀ hf hh).mp (by linarith only [ha])],
    by linarith only [(sq_eq_sq₀ hg hh).mp (by linarith only [hb])]⟩

theorem root_pi (hr : Data θ d r) (b : ℝ) :
    front θ d b π r = Fan.size θ d r - offset θ d r ∧
    back θ d b π r = Fan.size θ d r + offset θ d r := by
  have ha := root_pos hr b π
  have hb := root_neg hr b π
  rw [cos_pi] at ha hb
  have hh : 0 ≤ Fan.size θ d r := by linarith only [hr.range.1]
  have hf : 0 ≤ front θ d b π r + offset θ d r :=
    add_nonneg (hr.exit_pos ..).le hr.offset_bounds.1.le
  have hg : 0 ≤ back θ d b π r - offset θ d r := by
    unfold back
    linarith only [(hr.ray_bounds (b+π) (b+π)).1,hr.offset_bounds.2]
  exact ⟨by linarith only [(sq_eq_sq₀ hf hh).mp (by linarith only [ha])],
    by linarith only [(sq_eq_sq₀ hg hh).mp (by linarith only [hb])]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact
end
