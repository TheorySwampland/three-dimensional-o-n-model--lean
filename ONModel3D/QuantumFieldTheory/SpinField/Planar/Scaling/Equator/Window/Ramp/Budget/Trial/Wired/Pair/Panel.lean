module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Dilation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing two spin insertions against the remote charge -/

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

open Critical (mem_box_norm)
open NonGaussian.Threshold (axial_antitone)
open Thermal.Length.Arrival (place place_eq)

variable {ν : State} {α C A : ℝ} {s d N L : ℕ}

def TwoPoint (ν : State) (A : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → 100*r ≤ d →
    ∀ x y : ↥(box N), x.val ∈ box r → y.val ∈ box r →
      four (graph d N) none none (some x) (some y) 1 ≤
        A * axial ν r * (amplitude ν d / amplitude ν r)

def panel (s d : ℕ) {N : ℕ} (x : ↥(box N)) : ℝ :=
  ∑ z ∈ box (3*s), four (graph d N) none none (some x) (sample N z) 1

theorem auxiliary (hL : L ≤ N) : ∃ x : ↥(box N), ‖x.val‖ = (L:ℝ) := by
  let z : Site := Pi.single 0 (L:ℤ)
  have hz : ‖z‖ = (L:ℝ) := by
    rw [show z = Pi.single 0 (L:ℤ) by rfl,Pi.norm_single,Int.norm_eq_abs,
      Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  exact ⟨⟨z,mem_box_norm.mpr (hz.trans_le (Nat.cast_le.mpr hL))⟩,hz⟩

private theorem radius (h : Growth ν α C) (hA : 0 < A)
    (hs : 1 ≤ s) (hl : 3 ≤ L) (d : ℕ) :
    A * axial ν (L*s) * (amplitude ν d / amplitude ν (L*s)) ≤
    A * (C * (L:ℝ)^2) * axial ν s * (amplitude ν d / amplitude ν s) := by
  have hu : s ≤ L*s := Nat.le_mul_of_pos_left s (by omega)
  have ht := axial_antitone h.free hu
  have hb := amplitude_pos h.free d
  have hv := amplitude_pos h.free s
  have hw := amplitude_pos h.free (L*s)
  have hh : amplitude ν d / amplitude ν (L*s) ≤
      C * (L:ℝ)^2 * (amplitude ν d / amplitude ν s) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hw hv,mul_right_comm,
      mul_comm _ (amplitude ν d)]
    exact mul_le_mul_of_nonneg_left (dilation h hs hu le_rfl) hb.le
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ht hA.le) hh
    (div_nonneg hb.le hw.le) (mul_nonneg hA.le (axial_pos h.free _).le)).trans_eq ?_
  ring

theorem panel_le (h : Growth ν α C) (hA : 0 < A) (hp : TwoPoint ν A)
    (hs : 1 ≤ s) (hl : 3 ≤ L) (hd : 100 * (L*s) ≤ d) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ↥(box N), ‖x.val‖ = ↑(L*s:ℕ) →
      panel s d x ≤ (343 * A * C * (L:ℝ)^2) * (s:ℝ)^3 *
        (leg ν s)^2 * (amplitude ν d / amplitude ν s) := by
  have hL := Nat.mul_le_mul_right s hl
  filter_upwards [eventually_ge_atTop (3*s),hp d (by omega)] with N hN hn
  intro x hx
  have hh : ∀ z ∈ box (3*s),
      four (graph d N) none none (some x) (sample N z) 1 ≤
      A * (C * (L:ℝ)^2) * axial ν s * (amplitude ν d / amplitude ν s) := by
    intro z hz
    have he : (place N 0 z).val = z := by
      rw [place_eq (fun _ hu => Critical.Cut.box_subset hN
        (by rwa [zero_add])) _ hz,zero_add]
    refine (hn (L*s) (by omega) hd x (place N 0 z) (mem_box_norm.mpr hx.le)
      ?_).trans (radius h hA hs hl d)
    rw [he]
    exact Critical.Cut.box_subset hL hz
  have hv := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul] at hv
  have hm : ((box (3*s)).card:ℝ) ≤ (7*(s:ℝ))^3 := by
    have : (box (3*s)).card ≤ (7*s)^3 := by
      rw [Pressure.box_card]
      exact Nat.pow_le_pow_left (by omega) _
    exact_mod_cast this
  have ha := axial_pos h.free s
  have hb := amplitude_pos h.free d
  have ho := amplitude_pos h.free s
  have hc := h.constant_pos
  refine (hv.trans (mul_le_mul_of_nonneg_right hm (by positivity))).trans_eq ?_
  rw [leg_sq h.free]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
end
