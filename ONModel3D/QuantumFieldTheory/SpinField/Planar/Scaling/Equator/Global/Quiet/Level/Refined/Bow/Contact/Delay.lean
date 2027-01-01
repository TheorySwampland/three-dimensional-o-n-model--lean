module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! If the earlier point belongs only to the reference disk,
retreat by a fraction of the radial increment. The resulting point
belongs to both original regions, and the common buffer covers the
retreat. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact

open Metric Set Real
open Bow.Fan (Chart Rim reach Sweep)
open Latitude (widths)

variable {θ d u β w l r s : ℝ} {g : Chart} {X Y : ℝ → Set ℂ}

theorem reach_shift (p q x y : ℂ) :
    reach p q y ≤ dist y x + reach p q x := by
  rcases Fan.near p q x with he|he
  · rw [← he]
    exact (min_le_left ..).trans (dist_triangle ..)
  rw [← he]
  exact (min_le_right ..).trans (dist_triangle ..)

namespace Panel

theorem lag (e : Panel θ d u β w l) {a : ℝ} (ha : 0 ≤ a)
    (hs : r + constant/10*w*a < s) :
    50000*β*a < (s-r)/1000000 := by
  unfold constant at hs
  linarith only [mul_le_mul_of_nonneg_right e.fits.lower ha,hs,
    mul_nonneg e.scene.positive.le ha]

theorem retreat (e : Panel θ d u β w l) (hv : Sweep 50000 β X Y g)
    (hr : r ∈ widths) (hs : s ∈ widths) {x : ℂ} (hx : x ∈ g.disk r)
    (he : r + constant/10*w*reach (g.start r) (g.finish r) x < s) :
    ∃ y ∈ X r ∩ Y r, dist x y ≤ (s-r)/500 := by
  have hh := hv.rim r hr
  have hh' := e.lag (Fan.reach_nonneg ..) he
  have h₀ := mul_nonneg (mul_pos (by norm_num : (0:ℝ) < 50000) e.scene.positive).le
    (Fan.reach_nonneg (g.start r) (g.finish r) x)
  let a := (s-r)/500
  let y := g.center r + (1-a) • (x-g.center r)
  have ha : 0 < a := by unfold a; linarith only [hh',h₀]
  have hb : 0 ≤ 1-a := by unfold a; linarith only [hr.1,hs.2]
  have hd : dist x (g.center r) < g.radius r := mem_ball.mp hx
  have hm : dist x y ≤ a := by
    rw [dist_eq_norm,show x-y = a • (x-g.center r) by unfold y; module,
      norm_smul,Real.norm_of_nonneg ha.le,← dist_eq_norm]
    exact mul_le_of_le_one_right ha.le (hd.le.trans hh.size.2)
  refine ⟨y,?_,hm⟩
  by_contra hn
  have hl := hh.low y hn
  have hk : dist y (g.center r) ≤ (1-a) * g.radius r := by
    rw [dist_eq_norm,show y - g.center r = (1-a) • (x-g.center r) by unfold y; abel,
      norm_smul,Real.norm_of_nonneg hb,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hd.le hb
  have hg := reach_shift (g.start r) (g.finish r) x y
  rw [dist_comm y x] at hg
  have hf := mul_le_mul_of_nonneg_left hg
    (mul_pos (by norm_num : (0:ℝ) < 50000) e.scene.positive).le
  have ht := mul_le_mul e.fits.lower hm dist_nonneg e.pos.le
  have hu := mul_le_mul_of_nonneg_right e.tiny ha.le
  have hi : a = (s-r)/500 := rfl
  linarith only [hl,hk,hf,ht,hu,hh',mul_le_mul_of_nonneg_left hh.size.1 ha.le,hi,ha]

theorem later (e : Panel θ d u β w l) (hv : Sweep 50000 β X Y g)
    (hg : Margin g) (hu : Buffer X) (hy : Buffer Y)
    (hr : r ∈ widths) (hs : s ∈ widths) {x : ℂ} (hx : x ∈ X r ∪ Y r ∪ g.disk r)
    (he : r + constant/10*w*reach (g.start r) (g.finish r) x < s) :
    x ∈ X s ∩ Y s ∩ g.disk s := by
  have hh := e.lag (Fan.reach_nonneg ..) he
  have h₀ := mul_nonneg (mul_pos (by norm_num : (0:ℝ) < 50000) e.scene.positive).le
    (Fan.reach_nonneg (g.start r) (g.finish r) x)
  have ho : r < s := by linarith only [hh,h₀]
  rcases hx with hx|hx
  · refine ⟨hv.later r hr s hs x hx (by linarith only [hh,ho]),mem_ball.mpr ?_⟩
    linarith only [(hv.rim r hr).high x hx,hg r hr s hs ho,
      dist_triangle x (g.center r) (g.center s),hh,ho]
  obtain ⟨y,hh',hd⟩ := e.retreat hv hr hs hx he
  exact ⟨⟨hu r hr s hs ho y hh'.1 x hd,hy r hr s hs ho y hh'.2 x hd⟩,
    hv.nested r hr s hs ho (subset_closure hx)⟩

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact
end
