module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Absorbing a two-charge loss at a fixed enlargement

The comparison uses a larger inner box, keeping the exterior unchanged.
The volume threshold may depend on both radii. -/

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

variable {ν : State} {α C K ε : ℝ} {a L s d : ℕ}

/-- The enlargement `a` is fixed before the small coefficient `ε`.
The cutoff ratio `L` and the ordinary term `K` may depend on it. -/
def Step (ν : State) (a L : ℕ) (K ε : ℝ) : Prop :=
  ∀ s d : ℕ, 1 ≤ s → L * s < d → ∀ᶠ N : ℕ in atTop,
    mass s d N ≤ K * (amplitude ν d / amplitude ν s) + ε * mass (a*s) d N

theorem iterate (h : Growth ν α C) (ha : 2 ≤ a) (hl : a ≤ L)
    (he : 0 ≤ ε) (he' : ε * (C * (a:ℝ)^2) ≤ 1/2)
    (ht : Step ν a L K ε) (hs : 1 ≤ s) (hd : s ≤ d) :
    ∀ᶠ N : ℕ in atTop, mass s d N * amplitude ν s ≤
      max (C * (L:ℝ)^2) (2*K) * amplitude ν d := by
  let B := max (C * (L:ℝ)^2) (2*K)
  have hB : 2*K ≤ B := le_max_right _ _
  have hb := amplitude_pos h.free d
  induction hn : d - s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hr : d ≤ L * s
    · exact Eventually.of_forall fun N => (short h hs hd hr N).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le)
    have hm : s < a * s := by
      have := Nat.mul_le_mul_right s ha
      omega
    have hu := (Nat.mul_le_mul_right s hl).trans (lt_of_not_ge hr).le
    have hn' : d - a*s < n := by omega
    have hh := ih _ hn' (hs.trans hm.le) hu rfl
    filter_upwards [ht s d hs (lt_of_not_ge hr),hh] with N hN hN'
    have h₀ := amplitude_pos h.free s
    have h₁ := dilation h hs hm.le (le_refl (a*s))
    have hx := mul_le_mul_of_nonneg_left h₁ (mul_nonneg he (nonneg (a*s) d N))
    have hy := mul_le_mul_of_nonneg_right he' (mul_nonneg (nonneg (a*s) d N)
      (amplitude_pos h.free (a*s)).le)
    have hz : ε * mass (a*s) d N * amplitude ν s ≤ (1/2) * (B * amplitude ν d) := by
      change mass (a*s) d N * amplitude ν (a*s) ≤ B * amplitude ν d at hN'
      linarith only [hx,hy,hN']
    have hf := mul_le_mul_of_nonneg_right hN h₀.le
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ h₀.ne'] at hf
    change _ ≤ B * amplitude ν d
    linarith only [hf,hz,mul_le_mul_of_nonneg_right hB hb.le]

theorem of_step (h : Growth ν α C) (ha : 2 ≤ a) (hl : a ≤ L)
    (he : 0 ≤ ε) (he' : ε * (C * (a:ℝ)^2) ≤ 1/2)
    (ht : Step ν a L K ε) :
    ∃ H : ℝ, 0 < H ∧ ∀ (o : Site) (s d : ℕ), 1 ≤ s → s ≤ d → Relay.SecondRate ν o s d H := by
  refine ⟨max (C * (L:ℝ)^2) (2*K),?_,?_⟩
  · have hc := h.constant_pos
    have hL : 0 < L := by omega
    exact lt_of_lt_of_le (by positivity) (le_max_left ..)
  intro o s d hs hd
  obtain ⟨N,hN,hb⟩ := ((eventually_ge_atTop (d+1)).and (iterate h ha hl he he' ht hs hd)).exists
  apply (tau_le hd hN o).trans
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (amplitude_pos h.free _)).mpr hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
end
