module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.First
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Eliminating the ordinary exterior reading from the exchange -/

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

open NonGaussian.Bridge (response_nonneg)
open Thermal.Exclusion.Wall.Response.Vector (uniform_harmonic)
open Thermal.Length.Weak.Exterior (hard)
open Thermal.Length.Arrival (four_nonneg)

variable {ν : State} {α C H : ℝ} {s d N : ℕ}

theorem roof (h : Growth ν α C) (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ s d N : ℕ, 1 ≤ s → s ≤ d →
      fixed (graph d N) none (inner s N) * leg ν s ≤ K * leg ν d := by
  obtain ⟨l,hl,K,M,hK,hM,hp⟩ := Thermal.Length.Remote.peaks ht
  obtain ⟨B,hB,hb⟩ := uniform_harmonic h.free ht hK.le hM (by omega : 1 ≤ l)
    (hp ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩)
  refine ⟨B*C,mul_pos hB h.constant_pos,fun s d N hs hd => ?_⟩
  rw [first_eq]
  have hh := (hb s (d+1) N hs (hd.trans (Nat.le_succ _))).trans
    (mul_le_mul_of_nonneg_left (Wired.ratio h hs) hB.le)
  rw [← mul_div_assoc,← mul_assoc] at hh
  exact (le_div_iff₀ (leg_pos h.free _)).mp hh

theorem price (h : Growth ν α C) (hs : 1 ≤ s) (hd : s ≤ d) (hN : d+1 ≤ N)
    (hr : fixed (graph d N) none (inner s N) * leg ν s ≤ H * leg ν d)
    (x : ↥(box N)) (hx : x.val ∈ box d) :
    mass s d N * leg ν s ≤
      (128 * C * H) * hard (graph d N) (inner s N) none (some x) := by
  let t := hard (graph d N) (inner s N) none (some x)
  have ht : 0 ≤ t := four_nonneg ..
  have hc := h.constant_pos
  have hl := leg_pos h.free s
  have hu := floor h (hs.trans hd) hN x hx
  have he : mass s d N * response (graph d N) 1 none (some x) ≤
      2 * (t * fixed (graph d N) none (inner s N)) :=
    exchange (graph d N) (inner s N) none (some x)
  apply le_of_mul_le_mul_right _ (leg_pos h.free d)
  change _ ≤ 128 * C * H * t * leg ν d
  linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg (nonneg s d N) hl.le),
    mul_le_mul_of_nonneg_right he (mul_nonneg hc.le hl.le),
    mul_le_mul_of_nonneg_right hr (mul_nonneg hc.le ht)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
end
