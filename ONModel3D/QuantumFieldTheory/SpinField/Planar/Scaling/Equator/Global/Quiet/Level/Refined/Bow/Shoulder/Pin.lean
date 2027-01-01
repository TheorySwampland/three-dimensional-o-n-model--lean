module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Panel
import Mathlib.Tactic.Linarith

/-! At a given contact fix one original cap through the
meeting point. Its power is close to the power of the reference
disk, providing a common barrier for all four Boolean combinations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Set Metric Real Biarc
open Latitude (widths)
open Bow.Fan (Chart Data Sweep reach)
open Bow.Contact (Panel constant)

structure Pin (θ d u β w l : ℝ) (g : Chart) (X Y : ℝ → Set ℂ)
    (p : ℝ → ℂ) (b : ℝ) : Prop where
  panel : Panel θ d u β w l
  sweep : Sweep 50000 β X Y g
  small : ∀ r ∈ widths, ‖g.center r‖ ≤ 1/100 ∧ g.radius r ≤ 1/2
  tip : p = g.start ∨ p = g.finish
  contact : ∀ r ∈ widths, Fan.score θ d r (p r) b = 0
  center : ∀ r ∈ widths, dist (Fan.post θ d b r) (g.center r) ≤ 100*β

variable {θ d u β w l b r : ℝ} {g : Chart} {X Y : ℝ → Set ℂ} {p : ℝ → ℂ}

namespace Pin

theorem distance (h : Pin θ d u β w l g X Y p b) (hr : r ∈ widths) :
    dist (p r) (g.center r) = g.radius r :=
  h.tip.elim (fun he => he.symm ▸ (h.sweep.rim r hr).start)
    (fun he => he.symm ▸ (h.sweep.rim r hr).finish)

theorem unit (h : Pin θ d u β w l g X Y p b) (hr : r ∈ widths) : ‖p r‖ ≤ 2/3 := by
  have hi := dist_triangle (p r) (g.center r) 0
  rw [dist_zero_right,dist_zero_right,h.distance hr] at hi
  linarith only [hi,(h.small r hr).1,(h.small r hr).2]

theorem visible (h : Pin θ d u β w l g X Y p b) (hr : r ∈ widths) :
    -(2/3:ℝ) ≤ scaled θ r (p r) 0 := by
  have ht := h.panel.scene.base
  have hh : ‖Level.orbit (θ,r) • p r‖ ≤ 2 := by
    rw [norm_smul,Real.norm_of_nonneg (orbit_pos (z := (θ,r)) ⟨ht,hr⟩).le]
    linarith only [mul_le_mul (Fan.zoom ht hr).2 (h.unit hr) (norm_nonneg _) (by norm_num)]
  rw [scaled,stereo_zero,le_div_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,sq_nonneg ‖Level.orbit (θ,r) • p r‖]

theorem altitude (h : Pin θ d u β w l g X Y p b) (hr : r ∈ widths) :
    Tip.altitude d b (scaled θ r (p r)) = cos r := by
  have hh := altitude_eq (h.panel.scene.view hr) (p r) b
  rw [h.contact r hr,mul_zero,div_eq_zero_iff] at hh
  exact sub_eq_zero.mp (hh.resolve_right (Latitude.widths_sin hr).ne')

theorem reach_le (h : Pin θ d u β w l g X Y p b) (x : ℂ) (r : ℝ) :
    reach (g.start r) (g.finish r) x ≤ dist x (p r) := by
  rcases h.tip with rfl|rfl
  · exact min_le_left ..
  exact min_le_right ..

end Pin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
