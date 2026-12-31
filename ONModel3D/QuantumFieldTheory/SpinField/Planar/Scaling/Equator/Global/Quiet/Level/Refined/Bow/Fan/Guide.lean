module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Advance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A moving diameter through the two reference crossings.
Strict increase of each half of the diameter gives strict nesting
of the disks, even though the midpoint itself also moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Real Set Metric
open Latitude (widths belt)

structure Guide (g : Chart) : Prop where
  center : Steady 20 g.center
  start : Steady 20 g.start
  finish : Steady 20 g.finish
  radius : Steady 20 g.radius
  nested : ∀ r ∈ widths, ∀ s ∈ widths, r < s → closure (g.disk r) ⊆ g.disk s
  bound : ∀ r ∈ widths, ‖g.center r‖ ≤ 1
  size : ∀ r ∈ widths, g.radius r ∈ Icc (1/20) 1
  near : ∀ r ∈ widths, dist (g.start r) (g.center r) = g.radius r
  far : ∀ r ∈ widths, dist (g.finish r) (g.center r) = g.radius r
  proper : ∀ r ∈ widths, g.start r ≠ g.finish r

def line (v : ℝ) (p q : ℝ → ℝ) : Chart where
  center r := ((p r-q r)/2) • unit v
  radius r := (p r+q r)/2
  start r := p r • unit v
  finish r := (-q r) • unit v

theorem dist_line (a b v : ℝ) : dist (a • unit v) (b • unit v) = |a-b| := by
  rw [dist_eq_norm,← sub_smul,norm_smul,unit_norm,mul_one,Real.norm_eq_abs]

structure Growing (p : ℝ → ℝ) : Prop where
  steady : Steady 20 p
  bounds : ∀ r ∈ widths, p r ∈ Icc (2/25) (1/2)
  strict : StrictMonoOn p widths

variable {θ d : ℝ} {p q : ℝ → ℝ}

theorem growing (ht : θ ∈ belt) (hd : d ∈ Ioc (0:ℝ) (1/1000)) (u v : ℝ) :
    Growing (exit θ d u v) :=
  ⟨steady_exit ht hd u v,fun _ hr => (Data.mk ht hd hr).ray_bounds u v,
    fun _ hr _ hs he => sub_pos.mp ((Data.mk ht hd hr).advance ⟨ht,hd,hs⟩ he u v).1⟩

theorem guide (hp : Growing p) (hq : Growing q) (v : ℝ) : Guide (line v p q) := by
  have he (r : ℝ) (hr : r ∈ widths) (s : ℝ) (hs : s ∈ widths) :
      |p r-p s| ≤ 20*|r-s| ∧ |q r-q s| ≤ 20*|r-s| := by
    simpa only [Real.dist_eq] using And.intro (hp.steady r hr s hs) (hq.steady r hr s hs)
  constructor
  · intro r hr s hs
    obtain ⟨h,k⟩ := he r hr s hs
    rw [line,dist_line]
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp h,abs_le.mp k])
  · intro r hr s hs
    rw [line,dist_line]
    exact (he r hr s hs).1
  · intro r hr s hs
    rw [line,dist_line,neg_sub_neg,abs_sub_comm]
    exact (he r hr s hs).2
  · intro r hr s hs
    obtain ⟨h,k⟩ := he r hr s hs
    rw [Real.dist_eq]
    dsimp only [line]
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp h,abs_le.mp k])
  · intro r hr s hs ht x hx
    have ha := mem_closedBall.mp (closure_ball_subset_closedBall hx)
    refine mem_ball.mpr ((dist_triangle x ((line v p q).center r) _).trans_lt ?_)
    have hh := hp.strict hr hs ht
    have hk := hq.strict hr hs ht
    dsimp only [line] at ha ⊢
    rw [dist_line,← lt_sub_iff_add_lt',abs_lt]
    constructor <;> linarith only [ha,hh,hk]
  · intro r hr
    dsimp only [line]
    rw [norm_smul,unit_norm,mul_one,Real.norm_eq_abs]
    exact abs_le.mpr (by constructor <;>
      linarith only [(hp.bounds r hr).1,(hp.bounds r hr).2,(hq.bounds r hr).1,(hq.bounds r hr).2])
  · intro r hr
    dsimp only [line]
    exact ⟨by linarith only [(hp.bounds r hr).1,(hq.bounds r hr).1],
      by linarith only [(hp.bounds r hr).2,(hq.bounds r hr).2]⟩
  · intro r hr
    dsimp only [line]
    rw [dist_line,abs_of_nonneg (by linarith only [(hp.bounds r hr).1,(hq.bounds r hr).1])]
    ring
  · intro r hr
    dsimp only [line]
    rw [dist_line,abs_of_nonpos (by linarith only [(hp.bounds r hr).1,(hq.bounds r hr).1])]
    ring
  intro r hr
  apply dist_pos.mp
  dsimp only [line]
  rw [dist_line]
  exact abs_pos.mpr (by linarith only [(hp.bounds r hr).1,(hq.bounds r hr).1])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
