module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Score
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A small return from a remote auxiliary spin

The cut radius is chosen first. The auxiliary spin is then taken
a fixed, larger multiple of the original radius away. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair

open MeasureTheory Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos axial axial_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (freeGraph response)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot root fixed)
open Thermal.Length.Weak (left mem_left sample)
open Thermal.Length.Arrival (four)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Plan.Scale

open Thermal.Length.Weak (fixed_merged level level_slide)
open Thermal.Exclusion.Wall.Response.Vector (level_eq)
open Thermal.Dose.Transport (magnet)
open Critical (mem_box_norm slidingConstant)

variable {ν : State} {α C H : ℝ} {s d N L a : ℕ}

private theorem away (hl : 2 * a ≤ L) (hd : 2 * (L*s) ≤ d)
    (x : ↥(box N)) (hx : ‖x.val‖ = ↑(L*s : ℕ)) :
    ∀ i ∈ left (a*s) N ∪ outside (d+1) N, ((L*s:ℕ):ℝ) ≤ 4*‖i.val-x.val‖ := by
  intro i hi
  rcases mem_union.mp hi with h|h
  · have hb := mem_box_norm.mp (mem_left.mp h)
    have he : 2 * ((a*s:ℕ):ℝ) ≤ ↑(L*s:ℕ) := by exact_mod_cast
      (show 2 * (a*s) ≤ L*s by rw [← mul_assoc]; exact Nat.mul_le_mul_right s hl)
    have ht := norm_le_norm_sub_add x.val i.val
    rw [norm_sub_rev] at ht
    linarith only [hb,he,hx,ht,norm_nonneg x.val]
  have hb : (d:ℝ) < ‖i.val‖ := lt_of_not_ge fun h' =>
    outside_iff.mp h (mem_box_norm.mpr h')
  have he : 2 * ((L*s:ℕ):ℝ) ≤ d := by exact_mod_cast hd
  linarith only [hx,hb,he,norm_le_norm_sub_add i.val x.val,norm_nonneg x.val]

theorem remote (hc : Cap H N) (hs : 1 ≤ s) (hl : 2 * a ≤ L) (hl' : 1 ≤ L)
    (hd : 2 * (L*s) ≤ d) (x : ↥(box N)) (hx : ‖x.val‖ = ↑(L*s : ℕ)) :
    fixed (graph d N) (some x) (inner (a*s) N) ≤ H * level betaChi (L*s) := by
  have hi : x.val ∈ box d := mem_box_norm.mpr
    (hx.trans_le (Nat.cast_le.mpr (by omega)))
  have ho : oneRoot (outside (d+1) N) x = some x := by
    rw [oneRoot,ite_eq_right (show x ∉ outside (d+1) N from fun h => outside_iff.mp h hi)]
  have hh := fixed_merged (freeGraph betaChi_pos.le (box N)) (outside (d+1) N) (left (a*s) N) x
  rw [ho] at hh
  exact hh.trans (hc (L*s) (one_le_mul_of_one_le_of_one_le hl' hs) x _ (away hl hd x hx))

theorem distant (h : Growth ν α C) (ht : Current.BoundedTwist)
    {ε : ℝ} (he : 0 < ε) (a : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ s d N : ℕ, 1 ≤ s → 2 * (L*s) ≤ d →
      ∀ x : ↥(box N), ‖x.val‖ = ↑(L*s : ℕ) →
      fixed (graph d N) (some x) (inner (a*s) N) ≤ ε * leg ν s := by
  obtain ⟨H,hH,hc⟩ := cap ht
  let z := H * Real.sqrt C / ε
  obtain ⟨l,hl⟩ := exists_nat_gt (z^2 * slidingConstant)
  filter_upwards [eventually_ge_atTop l,eventually_ge_atTop (2*a),
    eventually_ge_atTop 1] with L h₁ h₂ h₃
  intro s d N hs hd x hx
  apply (remote (hc N) hs h₂ h₃ hd x hx).trans
  have h₄ : z^2 * slidingConstant * s ≤ ↑(L*s:ℕ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (hl.le.trans (Nat.cast_le.mpr h₁)) (Nat.cast_nonneg _)
  have hh := level_slide (β := betaChi) ⟨betaChi_pos,le_rfl⟩ hs
    (Nat.le_mul_of_pos_left s h₃) h₄
  have hc' := h.constant_pos
  have hu : level betaChi s ≤ Real.sqrt C * leg ν s := by
    rw [level_eq h.free,magnet,leg,← Real.sqrt_mul hc'.le]
    exact Real.sqrt_le_sqrt (h.density s hs).2
  have h₅ := hh.trans hu
  unfold z at h₅
  rw [div_mul_eq_mul_div,div_le_iff₀ he,mul_right_comm,mul_right_comm _ (leg ν s)] at h₅
  exact le_of_mul_le_mul_right (by simpa only [mul_assoc,mul_comm,mul_left_comm] using h₅)
    (Real.sqrt_pos.mpr hc')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
end
