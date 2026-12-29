module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Pin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The wired one-arm response on the inner box is comparable
pointwise at the outer scale. At the inner scale its square costs
at most a fixed multiple of the unit used for ordinary rows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread

open StatisticalMechanics PhaseDiagram Critical
open NonGaussian.Bridge (freeGraph)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Thermal.Ring.Patch (fixed)
open Thermal.Length.Weak (level remote_of_boundedTwist)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Thermal.Length (in_band)
open NonGaussian.Threshold (boxDensity)
open Equator.Window.Ramp.Budget.Trial.Wired.Spread (far)
open Thermal.Length.Return (Active)

variable {e c : ℝ} {s d N : ℕ} {β : Length.Band}

private theorem level_large (hc : 0 < c) (hd : 1 ≤ d) (hm : (d:ℝ)*m β ≤ 1)
    (h : Length.Density 8 c) :
    Thermal.Length.Weak.level β d ≤ Real.sqrt (c⁻¹ * 8^3) * leg (XY.freeState β) (8*d) := by
  have hv := Length.Return.Active.band β
  have ha : 0 < leg (XY.freeState β) (8*d) := Real.sqrt_pos.mpr (hv.axial_pos _)
  have h₀ : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hm' : ((8 * d:ℕ):ℝ)*m β ≤ 8 := by push_cast; linarith only [hm]
  have hu := (le_inv_mul_iff₀ hc).mpr (h β β.property (8*d) (by omega) hm')
  apply le_of_sq_le_sq _ (by positivity)
  rw [Length.Weak.level_sq (in_band β.property),mul_pow,
    Real.sq_sqrt (by positivity),leg,Real.sq_sqrt (hv.axial_pos _).le,div_le_iff₀ (by positivity)]
  unfold boxDensity at hu
  have he := (div_le_iff₀ (show 0 < ((8*d:ℕ):ℝ)^3 by positivity)).mp hu
  refine (Length.mono (in_band β.property) (by omega : d ≤ 8*d)).trans (he.trans_eq ?_)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  change c⁻¹ * NonGaussian.Threshold.axial (XY.freeState β) (8*d) * (8*(d:ℝ))^3 = _
  ring

private theorem root_lower (β : Length.Band) (hd : 1 ≤ d) (hN : d+1 ≤ N) (x : ↥(box N))
    (hx : x.val ∈ box d) :
    leg (XY.freeState β) (8*d) / 2 ≤ fixed (freeGraph (in_band β.property).1.le (box N)) x (outside (d+1) N) := by
  refine le_trans ?_ (arm_le_fixed β hN hx)
  have h₀ : move 0 (box d) = box d := by
    ext i
    simpa using mem_move (Λ := box d) 0 i
  simpa only [leg, h₀] using Probe.arm_lower β 0 hd
    (show x.val ∈ move 0 (box d) by rw [h₀]; exact hx)

theorem prices (ht : Current.BoundedTwist) (he : 0 < e) :
    ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ (β : Length.Band) (s d N : ℕ), 1 ≤ s → 100*s ≤ d → (d:ℝ)*m β ≤ 1 → d+1 ≤ N →
      ∀ x y : ↥(box N), x.val ∈ box s → y.val ∈ box s →
        let f := fun u => fixed (freeGraph (in_band β.property).1.le (box N)) u (outside (d+1) N)
        0 < f x ∧ f x ≤ K * f y ∧ f x * f y ≤ (K-1) * (e * Thermal.Length.Weak.level β s ^ 2) := by
  obtain ⟨l,hl,K₀,M,hK,hM,hp'⟩ := Length.Remote.peaks ht
  obtain ⟨hw⟩ := (hp'.ends (by omega)).input hK.le hM ht
  obtain ⟨c,hc,hc'⟩ := hw.density 8
  obtain ⟨H,hH,hu⟩ := remote_of_boundedTwist ht
  have hp := zero_lt_one.trans_le hH
  refine ⟨max (2 * H * Real.sqrt (c⁻¹ * 8^3)) (1 + H^2/e),?_⟩
  intro K hk β s d N hs hd hm hN x y hx hy f
  have hsd : s ≤ d := by omega
  have hl (u : ↥(box N)) (h₀ : u.val ∈ box s) : leg (XY.freeState β) (8*d) / 2 ≤ f u :=
    root_lower β (hs.trans hsd) hN u (Critical.Cut.box_subset hsd h₀)
  have hpos (u : ↥(box N)) (h₀ : u.val ∈ box s) : 0 < f u :=
    (half_pos (Real.sqrt_pos.mpr ((Active.band β).axial_pos _))).trans_le (hl u h₀)
  have hhi (u : ↥(box N)) (h₀ : u.val ∈ box s) (r) (hr : 1 ≤ r) (hr' : r ≤ d) :
      f u ≤ H * Thermal.Length.Weak.level β r :=
    hu β (in_band β.property) r hr N u (outside (d+1) N)
      fun i hi => (Nat.cast_le.mpr hr').trans (far hd u h₀ i hi)
  refine ⟨hpos x hx, ?_, ?_⟩
  · have hr := (hhi x hx d (hs.trans hsd) le_rfl).trans
      (mul_le_mul_of_nonneg_left (level_large hc (hs.trans hsd) hm hc') hp.le)
    have hc := Real.sqrt_nonneg (c⁻¹ * 8^3)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread
