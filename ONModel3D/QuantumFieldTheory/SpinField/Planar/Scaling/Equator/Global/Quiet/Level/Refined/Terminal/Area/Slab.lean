module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Area.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Uniform
import Mathlib.Tactic.Linarith

/-! Choose a single physical center on each radial slab from its first available change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Area

open Set Metric Biarc
open Latitude (belt widths)
open Refined.Cell (envelope)
open Loop (patch)
open Loop.Ratio (radius)
open scoped Pointwise

variable {A h L l a b s C R θ κ : ℝ} {p z y : ℂ} {f k : Frame}
    {F E U V W : Set ℂ} {n : ℕ}

theorem slab {F E : ℝ → Set ℂ} (m : Motion n C θ h F E)
    (ht : θ ∈ belt) (hL : L ∈ Ioc (0:ℝ) (1/10^80)) (hc : C*h ≤ L/2)
    (hC : 0 < C) (a : ℝ) :
    ∃ p : ℂ, ball p (1000*L) ⊆ ball 0 10 ∧
      ∀ r ∈ widths, r ∈ Icc a (a+L/C) →
      view θ r (E r) \ view θ r (F r) ⊆ closedBall p (2*L) := by
  by_cases hn : ∃ s ∈ widths, s ∈ Icc a (a+L/C) ∧
      (view θ s (E s) \ view θ s (F s)).Nonempty
  · obtain ⟨s,hs,hs',y,hy⟩ := hn
    obtain ⟨q,hq,hq'⟩ := m.tip
    have hz : (θ,s) ∈ patch := ⟨ht,hs⟩
    refine ⟨y,?_,?_⟩
    · have hy' : ‖y‖ ≤ 8 := by
        obtain ⟨z,hz',he⟩ := (show ∃ z ∈ E s, orbit (θ,s) • z = y from hy.1)
        rw [← he,norm_smul,Real.norm_of_nonneg (orbit_pos hz).le]
        have hh := mem_ball_zero_iff.mp ((m.inside s hs).2 hz')
        exact (mul_le_mul (Strong.orbit_bounds hz).2
          (hh.trans (Cell.hull_small (ratio_mem hz))).le (norm_nonneg _) (by norm_num)).trans
            (by norm_num)
      intro w hw
      rw [mem_ball_zero_iff]
      have hu := dist_triangle w y 0
      rw [dist_zero_right,dist_zero_right] at hu
      linarith only [hu,mem_ball.mp hw,hy',hL.2]
    intro r hr hr' w hw
    have h₁ : |r-s| ≤ L/C := abs_le.mpr (by constructor <;>
      linarith only [hs'.1,hs'.2,hr'.1,hr'.2])
    have h₂ := (hq r hr s hs).trans (by
      rw [mul_comm]
      exact (le_div_iff₀ hC).mp h₁ : C*|r-s| ≤ L)
    have h₃ := mem_closedBall.mp (hq' s hs hy)
    rw [dist_comm] at h₃
    exact mem_closedBall.mpr (by linarith only [h₂,h₃,hc,mem_closedBall.mp (hq' r hr hw),       dist_triangle w (q r) y,dist_triangle (q r) (q s) y])
  exact ⟨0,ball_subset_ball (by linarith only [hL.2]),fun r hr hr' w hw =>
    (hn ⟨r,hr,hr',w,hw⟩).elim⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Area
end
