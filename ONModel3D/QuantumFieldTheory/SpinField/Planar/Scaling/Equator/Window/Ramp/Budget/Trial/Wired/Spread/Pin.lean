module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Remote

/-! The wired one-arm response on the inner box is comparable
pointwise at the outer scale. At the inner scale its square costs
at most a fixed multiple of the unit used for ordinary rows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread

open StatisticalMechanics PhaseDiagram Critical
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Thermal.Ring.Patch (fixed)
open Thermal.Length.Weak (level remote_of_boundedTwist)
open Plan.Scale

variable {ν : State} {α C e : ℝ} {s d N : ℕ}

theorem far (hd : 100*s ≤ d) (x : ↥(box N)) (hx : x.val ∈ box s)
    (i : ↥(box N)) (hi : i ∈ outside (d+1) N) : (d:ℝ) ≤ 4 * ‖i.val-x.val‖ := by
  have hn := outside_iff.mp hi
  rw [Nat.add_sub_cancel, mem_box_norm, not_le] at hn
  have he : 100*(s:ℝ) ≤ d := by exact_mod_cast hd
  linarith only [hn, he, mem_box_norm.mp hx, norm_le_norm_sub_add i.val x.val,
    Nat.cast_nonneg (α := ℝ) s]

theorem root_lower (h : Growth ν α C) (hd : 1 ≤ d) (hN : d+1 ≤ N) (x : ↥(box N))
    (hx : x.val ∈ box d) :
    leg ν (8*d) / 2 ≤ fixed (freeGraph betaChi_pos.le (box N)) x (outside (d+1) N) := by
  refine le_trans ?_ (arm_le_fixed hN hx)
  have h₀ : move 0 (box d) = box d := by
    ext i
    simpa using mem_move (Λ := box d) 0 i
  simpa only [leg, h₀] using Relay.arm_lower h.free 0 hd
    (show x.val ∈ move 0 (box d) by rw [h₀]; exact hx)

theorem prices (h : Growth ν α C) (ht : Current.BoundedTwist) (he : 0 < e) :
    ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ s d N : ℕ, 1 ≤ s → 100*s ≤ d → d+1 ≤ N →
      ∀ x y : ↥(box N), x.val ∈ box s → y.val ∈ box s →
        let f := fun u => fixed (freeGraph betaChi_pos.le (box N)) u (outside (d+1) N)
        0 < f x ∧ f x ≤ K * f y ∧ f x * f y ≤ (K-1) * (e * level betaChi s ^ 2) := by
  obtain ⟨H,hH,hu⟩ := remote_of_boundedTwist ht
  have hp := zero_lt_one.trans_le hH
  refine ⟨max (2 * H * Real.sqrt (C * 8^3)) (1 + H^2/e),?_⟩
  intro K hk s d N hs hd hN x y hx hy f
  have hsd : s ≤ d := by omega
  have hl (u : ↥(box N)) (h₀ : u.val ∈ box s) : leg ν (8*d) / 2 ≤ f u :=
    root_lower h (hs.trans hsd) hN u (Critical.Cut.box_subset hsd h₀)
  have hpos (u : ↥(box N)) (h₀ : u.val ∈ box s) : 0 < f u :=
    (half_pos (leg_pos h.free _)).trans_le (hl u h₀)
  have hhi (u : ↥(box N)) (h₀ : u.val ∈ box s) (r) (hr : 1 ≤ r) (hr' : r ≤ d) :
      f u ≤ H * level betaChi r :=
    hu betaChi ⟨betaChi_pos, le_rfl⟩ r hr N u (outside (d+1) N)
      fun i hi => (Nat.cast_le.mpr hr').trans (far hd u h₀ i hi)
  refine ⟨hpos x hx, ?_, ?_⟩
  · have hr := (hhi x hx d (hs.trans hsd) le_rfl).trans
      (mul_le_mul_of_nonneg_left (level_large h (hs.trans hsd)) hp.le)
    have hc := Real.sqrt_nonneg (C * 8^3)
    have h₁ := (le_max_left ..).trans hk
    refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (hpos y hy).le))
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (hl y hy) (mul_nonneg (by positivity : 0 ≤ 2 * H) hc))
  · have hu' := hhi x hx s hs hsd
    refine (mul_le_mul hu' (hhi y hy s hs hsd) (hpos y hy).le ((hpos x hx).le.trans hu')).trans ?_
    have h₂ := (le_max_right ..).trans hk
    have h₃ := (div_le_iff₀ he).mp (show H^2 / e ≤ K-1 by linarith only [h₂])
    rw [← sq, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread
